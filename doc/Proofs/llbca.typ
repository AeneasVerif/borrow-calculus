#import "../helpers.typ": *

$"LLBC"^alpha$ is LLBC with type annotations. The types $tau$ referred to below are BC types.
Note that we make all typing explicit. For instance, the $bot$ value contains a type _and_ an optional value (e.g., $#avbot($v^?$, $tau$)$): if it contains no value, then it is a "real" bottom (that is, an uninitialized value, a moved value, or a borrow that ended), while if it contains a value then it means it is a value that we type as a bottom. We also introduce "virtual" mutable loans (e.g., $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $(#ov($tau_f^i$))$)$) for the same reason (we sometimes want to type a value as a mutable loan).
Fake mutable loans $#avfml($alpha^?$, $v$)$ represent the simpler
`Subtype-MutableLoan-Right` case: they store only the target lifetime and the
wrapped value.

*Values:*
$
  v ::=& &"               "& "values" \
    & #avlit($(s, #kw("vis"))^?$, $v_"lit"$) && "literal with an optional symbolic id" \
    & #avvar($a$, $v$) && "opaque type variable" \
    & (#ov($v$)) && "tuple" \
    & #avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $(#ov($tau_f^i$))$) && "mutable loan" \
    & #avmb($ell$, $alpha_0$, $alpha^?$, $tau_("promise",0)$, $tau_"promise"$, $v_"cur"$) && "mutable borrow" \
    & #avdmb($alpha^?$, $tau_("promise",0)$, $tau_"promise"$, $tau_("cur",0)$, $tau_"cur"$, $v^?$) && "dead mutable borrow (with an optional value)" \
    & #avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $(#ov($tau_f^i$))$) && "cyclic mutable loan" \
    & #avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_("promise",0)$, $tau_"promise"$, $tau_("cur",0)$, $tau_"cur"$, $v_"cur"$) && "cyclic mutable borrow" \
    & #avpmb($ell$, $alpha_0$, $beta^?$, $tau_("promise",0)$, $tau_"promise"$, $tau_"cur"$, $v_"cur"$) && "pinned mutable borrow" \
    & #avvml($alpha_0$, $alpha$, $v$, $tau_f$, $(#ov($tau_f^i$))$) && "\"virtual\" mutable loan" \
    & #avfml($alpha^?$, $v$) && "fake mutable loan" \
    & #avsl($#kw("vis")$, $ell$, $alpha^?$, $v$) && "shared loan" \
    & #avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$) && "shared borrow" \
    & #avdsb($alpha^?$, $tau_0$, $tau$, $v^?$) && "dead shared borrow (with an optional value)" \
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
    & #avadt($Tau$, $n$, $#kw("cons")$, $(#ov($alpha^?$), theta_0)^?$, $#ov($tau$)$, $#ov($upsilon$)$, $#ov($eta$)$, $zeta^?$, $phi$) && "ADT (or constructor application)" \
    & #avvariants($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon$)$, $V$) && "set of variants" \
    & #avbot($v^?$, $tau$) && "bottom (with an optional value)" \
    & #avfnptr($f$, $#ov($tau$)$, $tau_"fn"$, $tau_("fn",0)$) && "function pointer" \
    & #avite($s$, $b$, $v$, $tau_(i,0)$, $tau$) && "conditional value" \
$

$
  v_"lit" ::= (#kw("transparent"), l i t) \
  l i t ::= #lltrue | #llfalse | n : tau_"int"
$

where $ell$ is a unique loan identifier, $alpha_0, alpha$ are lifetimes, and
$alpha^? ::= alpha | emptyset$ is an optional lifetime. Both VML lifetime
fields are concrete lifetimes. As in BC (see the ⚠ convention of the BC grammar), the notations $alpha$, $beta$
(resp. $alpha^?$, $beta^?$), with or without decorations, designate free lifetimes
(resp. optional free lifetimes), except in the syntax for function pointer creation;
bound lifetimes only appear inside the BC types.

Here $l i t$ is a concrete literal and $#kw("transparent")$ is a boolean:
BC sees the singleton $l i t$ when it is true, and the ordinary scalar type
$tau_(l i t)$ otherwise. The optional pair $(s, #kw("vis"))^?$ stores an identity $s$:
$#kw("vis")$ controls whether we toBC should retain it.
In $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$, $b$ records
which conditional branch contains the actual value $v$; $tau$ is the other
branch's BC type and $tau_(i,0)$ its initial view, unchanged by subtyping
(well-formed values satisfy $tau_(i,0) ssubtype tau$). We overload $#symbof($v$)$ to collect symbolic identifiers
in #llbca values. We show an excerpt of the rules here:
$
  #symbof($#avlit($#pnone$, $v_"lit"$)$) &::= emptyset \
  #symbof($#avlit($#psome($(s, #kw("vis"))$)$, $v_"lit"$)$) &::= {s} \
  #symbof($#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$)
    &::= {s} union #symbof($v$) union #symbof($tau_(i,0)$) union #symbof($tau$).
$
The operation otherwise recurses structurally, taking unions over lists and
optional values. It ignores bottom type annotations and the type arguments of
unfolded constructors and sets of variants, but still visits their concrete payloads.

An ADT value #avadt($Tau$, $n$, $#kw("cons")$, $(#ov($alpha^?$), theta_0)^?$, $#ov($tau$)$, $#ov($upsilon$)$, $#ov($eta$)$, $zeta^?$, $phi$) carries:
- $Tau$: the type identifier, and $n$: the constructor index;
- $#kw("cons")$: a boolean recording whether the value must be seen in BC as a
  folded ADT or as an unfolded constructor application;
- $(#ov($alpha^?$), theta_0)^? ::= #pnone | #psome($(#ov($alpha^?$), theta_0)$)$: an optional header, made of a list of
  optional lifetime arguments and the *pinned initial header* $theta_0$, a BC type
  $#tadt[$Tau$][$#ov($alpha^?_0$)$][$#ov($tau_0$)$]$: the type at which the value was folded, unchanged by
  subtyping, on which the shared views of the value are anchored (as the initial view $tau_0$ of a shared borrow);
- $#ov($tau$)$: type arguments, used only for layout when $#kw("cons")$ is true;
- $#ov($upsilon$)$: the field values;
- $#ov($eta$)$: the *hidden list*, the lifetimes instantiating the existential lifetimes of the
  constructor of a folded value ($[]$ for an unfolded value); they are not in $Gamma$
  (@sec-llbca-hidden);
- $zeta^?$: the *fold anchor*, the lifetime of the borrow whose kill-step folded the value
  (_Reorg-Forget-MutableBorrow_), or $emptyset$: the fields are typed in
  $#lkill($Gamma$, $zeta^?$)$;
- $phi$: whether the value was folded by _Reorg-Forget-MutableBorrow_; unlike $zeta^?$, it is
  kept when the anchor ends (BC never checked the forgettability of its folded type).

In #avvariants($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon$)$, $V$), $C_n$ is the actual constructor,
with field values $#ov($upsilon$)$, $V$ gives the BC field types of the other variants of the set
(well-formed values satisfy #vlookup($V$, $n$) $= #pnone$ and $n < V.#kw("length")$, see the local
well-formedness of sets of variants in @sec-llbca-hidden), and $#ov($tau$)$ is only used for layout.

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
mutable borrow $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v^?$)$ retains its
optional lifetime and exact BC promise/current types, together with pinned
initial promise/current views $tau_(p,0)$ and $tau_(c,0)$, unchanged by subtyping;
cyclic mutable borrows carry the same pins. A dead shared borrow
$#avdsb($alpha^?$, $tau_0$, $tau$, $v^?$)$ similarly retains its optional lifetime and
exact BC type, together with a pinned initial view $tau_0$.
As for $bot$, the optional value $v^?$ is a value that we type as a dead borrow
(#box[Subtype-MutableBorrow-Dead-Right], #box[Subtype-SharedBorrow-Dead-Right]). Well-formed values
satisfy $tau_p <= tau_(p,0)$ and $tau_(c,0) ssubtype tau_c$ (DMB, CMB), and
$tau_0 ssubtype tau$ (DSB); as for $#avbot($#psome($v$)$, $tau$)$, a retained value $v$
is forgettable (at $#kw("inside") = #kw("false")$) and compatible with the BC type
of the dead borrow. A retained nonempty
lifetime is temporary during lifetime-ending reorganization and is replaced
by $emptyset$ before that phase completes.
A pinned mutable borrow $#avpmb($ell$, $alpha_0$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_c$, $v_c$)$ is a borrow
that BC sees as dead ($#tmutb($beta^?$, $tau_p$, $tau_c$)$, with $beta^?$ dead and, as for dead
mutable borrows, nonempty only during lifetime-ending reorganization) and whose content $v_c$ is no longer
subtyped: BC's current view $tau_c$ is stored apart, so that $v_c$ keeps its kill-step
(@sec-llbca-hidden). Well-formed pinned mutable borrows satisfy $tau_p <= tau_(p,0)$,
$#jcompat($cal(D)$, $tau_p$, $tau_c$)$ and
$#phas_type($cal(D)$, $Delta$, $Gamma$, $emptyset$, $v_c$, $tau_c$)$, their content being well formed
at $#plftfilter($Gamma$, $alpha_0$, $Alpha$)$, and $Gamma tack.r #ldead($beta^?$)$.

*Type variables:*
A type-variable value is well formed when:
$
& #plocalwf($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avvar($a$, $v$)$, $b$) ::=
  exists tau. thin Delta[a] = tau
  and #plocalwf($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v$, $#lltrue$)
  and #phas_type($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v$, $tau$) \
& quad and #pvaluefrozen($Gamma$, $v$)
  and #pwellformed($cal(D)$, $#tobc($Delta$)$, $tau$)
  and (#jtyforget($Delta$, $a$) arrow.r.double
    #jforgetv($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("false")$, $v$)) \
& quad and (#jtycopy($Delta$, $a$) arrow.r.double #pcopyable($cal(D)$, $#tobc($Delta$)$, $tau$))
$

*Function pointers:*
A function pointer $#avfnptr($f$, $#ov($tau_j$)$, $tau_"fn"$, $tau_("fn",0)$)$ stores the
function $f$, its type arguments, its visible type $tau_"fn"$ (the BC type,
which may bind lifetimes) and its pinned initial visible type $tau_("fn",0)$, which
subtyping does not change and on which the shared views of the pointer are anchored
(as the initial view $tau_0$ of a shared borrow). The lifetime parameters of $f$ are
chosen when calling the pointer, so the value does not store lifetime arguments. We
maintain that $tau_"fn"$ is a function-pointer type, that
$cal(D), #tobc($Delta$), Gamma tack.r tau_("fn",0) ssubtype tau_"fn"$, and that
$tau_("fn",0)$ is a shared supertype of the signature of $f$ instantiated with some lifetimes
$#ov($kappa^?$)$ (free or $emptyset$ once ended), the fresh lifetimes $#ov($beta$)$ being
bound by $tau_("fn",0)$:
$exists #ov($beta$) #ov($kappa^?$). thin
#pfreshv($n$, $#ov($beta$)$, $#plfts($Gamma$) union #plfts($#ov($tau_j$)$)$) and
#ov($kappa^?$).#kw("length") = #dfield($f_d$, "lifetimes").#kw("length") and
cal(D), #tobc($Delta$), Gamma tack.r
#tfnsig($cal(D)$, $f$, $#ov($beta$)$, $#ov($kappa^?$)$, $#ov($tau_j$)$) ssubtype tau_("fn",0)$
where $tau_("fn",0) = #tfnptr($n$, $cal(C)_0$, $#ov($tau_k$)$, $tau$)$, and that this signature and the type
arguments $#ov($tau_j$)$ have valid lifetimes ($#jallvalid($Gamma$, $dot$)$: live, or $emptyset$ once ended). We also maintain:
$
& #dlookup($cal(D)$, $f$) = f_d and #ov($tau_j$).#kw("length") = #dfield($f_d$, "typeVars").#kw("length")
  and #pwellformed($cal(D)$, $#tobc($Delta$)$, $tau_"fn"$) \
& and (forall j. thin #pwellformed($cal(D)$, $#tobc($Delta$)$, $tau_j$))
  and (forall j. thin #symbof($tau_j$) = emptyset) \
& and (forall j. thin #dat($f_d$, "move", $j$) arrow.r.double #pmoveable($cal(D)$, $#tobc($Delta$)$, $tau_j$)) \
& and (forall j. thin #dat($f_d$, "forget", $j$) arrow.r.double exists #ov($beta'$). thin
  #pfreshv($n$, $#ov($beta'$)$, $#plfts($Gamma$) union #plfts($tau_("fn",0)$) union #plfts($#ov($tau_j$)$)$) \
& quad and #jforgetbc($cal(D)$, $#tobc($Delta$)$, $#lextend($Gamma$, $#ov($beta'$)$, $#topen($#ov($beta'$)$, $cal(C)_0$)$)$,
  $emptyset$, $#kw("false")$, $tau_j$))
  and #pwellformed($cal(D)$, $#tobc($Delta$)$, $tau_("fn",0)$)
$
Finally, for every lifetime $gamma$ fresh for $Gamma$ and every type argument $tau_j$, there
are lifetimes $#ov($beta'$)$ and a type $tau'_j$
such that
$#pfreshv($n$, $#ov($beta'$)$, $#plfts($Gamma$) union {gamma} union #plfts($tau_("fn",0)$) union #plfts($tau'_j$)$)$
and
$tau'_j = #preplacedead($Gamma'$, $gamma$, $tau_j$)$,
where
$Gamma' = #lextend($Gamma$, $#ov($beta'$)$, $#topen($#ov($beta'$)$, $cal(C)_0$)$)$,
$tau'_j$ is well formed, and $tau'_j$ satisfies the move, copy and forget clauses of $f$ for $j$
($#dat($f_d$, "copy", $j$) arrow.r.double #pcopyable($cal(D)$, $#tobc($Delta$)$, $tau'_j$)$, and
likewise for the move clause; the copy clause is only maintained for $tau'_j$, as ending a
lifetime of $tau_j$ makes it $emptyset$, which is not copyable), as
BC's _Eval-Call_ requires for a call of $f$ at these type arguments, the forget clause being
checked under $Gamma'_gamma$, which adds $gamma$ to $Gamma'$ below every live lifetime of
$Gamma'$. The dead lifetimes of the type argument in $Gamma'$ (in particular $emptyset$) are
replaced with $gamma$, as in _Eval-CallPtr-Body-Return_: a lifetime killed by the constraints
$cal(C)_0$ is thus treated as it will be once it has ended. At a call, the extension kills none of
the lifetimes occurring in the type arguments: they are live and the opened
constraints are satisfied by the live lifetime arguments of the call. $gamma$ is added after
the extension, so that $cal(C)_0$ cannot end it. Together, these
make the condition stable when lifetimes end and when constraints are added. The premises of
_Rv-FnPtr_ establish these invariants.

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
loan. A cyclic mutable borrow $#avcmb($ell$, $Alpha_c$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$ retains the borrowed value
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
An environment also carries a finite set $#eup($Omega$)$ of _upward hidden constraints_
$eta <= alpha$ from hidden lifetimes to live lifetimes of $Gamma$ (initially $emptyset$);
$#ewithup($Omega$, $U$)$ replaces $#eup($Omega$)$ with $U$, other environment operations and
environment-level judgements (subtyping, equality modulo compatible type annotations,
lifetime ending, expansion) preserve $#eup($Omega$)$ unchanged, $#tobc($Omega$)$ and the
conversion to LLBC ignore it, and lifetime renamings $sigma(Omega)$ and $#prename($rho$, $Omega$)$
map $#eup($Omega$)$ pointwise.

Anonymous bindings hold values overwritten by assignments that we preserve because
they may contain borrows or loans that we haven't ended yet (the assignment rule moves the
value it is about to overwrite into an anonymous binding (@sec-llbca-statements)).

We push an #eframe whenever we enter a function body.
When relating an #llbca environment to a BC environment, the BC environment only
talks about the current frame (there is thus no notion of frame in BC).
What makes this work is that we require the lifetimes that BC sees in the named bindings outside
the current frame, and the initial lifetimes of their borrows and loans that BC sees
($#pinitlfts($v$)$, @sec-llbca-hidden), to be frozen: this
way we make sure that reorganization leaves the BC view of the frame untouched
(this is our "framing rule"):
$
  #pouterfrozen($Gamma$, $Omega$) ::= forall x thin v. thin
    (#ebinding($x$, $v$)) in #ebindings($#eoutframes($Omega$)$) arrow.r.double
    #plftsnl($#tobc($v$)$) union #pinitlfts($v$) subset.eq #lhext($Gamma$, $Omega$).#kw("frozen")
$
A callee may thus end a lifetime that occurs at a position of an outer frame that BC does not see.

The initial lifetimes $#pinitlfts($v$)$ stop at an activated reserved loan: the given-back value
of its fake loan is not a position BC sees. The framing rule is continued through it by a second
conjunct. Call a path $Q$ of a value $u$ an _anchor_ when it is visible in $u$ and
reads an activated reserved loan with direct child $c$; when $c$ is a fake loan $#kw("FML") (gamma, w)$,
a _structural_ path $R$ of $w$ goes through tuple fields, boxes, the current values of mutable
borrows and the fields of constructed ADT values only. The conjunct reads these configurations on
the _peeled_ root $#ppeel($v$)$: the value $v$ with every shared-loan and conditional layer removed,
at every position,
$
  #ppeel($#kw("SL") (#kw("vis"), ell, alpha, w)$) = #ppeel($w$) quad
  #ppeel($#kw("ITE") (s, b, w, tau_0, tau)$) = #ppeel($w$)
$
and $#ppeel($dot$)$ commutes with every other constructor (it enters the content of loans,
borrows, fake loans, activated nodes, type-variable wrappers, cyclic and pinned borrows, and the
value retained by a bottom or a dead borrow). Then
$
  #pouteranchor($Gamma$, $Omega$) ::= forall x thin v. thin
    (#ebinding($x$, $v$)) in #ebindings($#eoutframes($Omega$)$) arrow.r.double
    & (forall Q thin c. thin Q "anchor of" #ppeel($v$) "with child" c arrow.r.double
      #kw("child_ok") (c, #lhext($Gamma$, $Omega$).#kw("frozen"))) \
    & and (forall Q thin R. thin Q "anchor of" #ppeel($v$) "with child" #kw("FML") (gamma, w) and
      R "structural in" w and w[R] = #kw("MB") (ell, alpha_0, ...) arrow.r.double
      alpha_0 in #lhext($Gamma$, $Omega$).#kw("frozen"))
$
Read on $v$ itself, the two parts would forget what lies below a shared loan or a conditional (a
structural path and the direct child stop there), and several steps peel such a layer off an outer
root (the drop of the dead hidden shared loans at the end of the End phase, the layout restoration
at a return, the switch expansion) while a shared reborrow inserts one: the unpeeled form is not
kept across them. These steps are the identity on the peeled root, or change only stored types.
The two parts read neither the stored types nor the current lifetime of a mutable borrow, so a
step that changes only these on the peeled root keeps them. Every in-place rewrite of an outer
root is such a step (a retarget by subtyping that rewrites the current lifetime of a borrow, the
layout restoration at a return, the switch expansion) or writes a folded value over a folded
value, a leaf, a dead borrow or a virtual mutable loan whose lifetime is frozen. The cyclic
representation change of a checked refinement keeps them too: it relates the peeled roots node by
node, keeping the kind and initial lifetime of every node, and it leaves every folded spine fixed,
so it exposes no folded ADT on a configuration path; every configuration of the new peeled root is
thus one of the old peeled root, with the same anchor, the same kind of direct child and the same
mutable borrows.
The peeled form implies the unpeeled one. It does not see through other layers: a fake loan, a
bottom value, an activated node. The conjunct relies on no step placing such a layer at a
configuration position of an outer root (the End rules write fake loans only over loans whose
lifetime ends, which the first part excludes at a direct child and which are never structural).
where $#kw("child_ok") (c, F)$ asks the initial lifetime of $c$ to be in $F$ when $c$ is a mutable
loan, a virtual mutable loan, a reserved loan or a cyclic reserved loan (the nodes a rule of the
End phase turns into a fake loan or a bare given-back value, asking the death of that lifetime), and
excludes a cyclic mutable loan. The second part is the pin-free form of the outer half of the
second clause of $#phiddenpinned($Gamma$, $Omega$)$ below anchors, with "frozen" for "protected": on such a path no node blocks pinning in a
well-formed value. Without it a callee could end, inside an outer frame's given-back value, a
borrow BC protects through the anchor's type. A third part, the absence at a structural position of
a node at which an End rule writes an unwrapped value (a hidden loan, a cyclic reserved borrow, a
reserved borrow with $#kw("res") = #kw("false")$), holds at every state with valid lifetimes and
closed cycles and is not stored; the End phase re-derives it at its start.
The framing rule is continued into the folded values of the outer frames by a third conjunct,
$#pouterunexposed($cal(D)$, $Gamma$, $Omega$)$: there the BC view stops at the fold's header, and the
conjunct asks instead that no MB a step of the current frame could expose to a wrap carries a lifetime
the current frame may still end. It reads the exposure of an MB and the protected lifetimes of the
hidden lifetimes' anchors, and is defined in @sec-llbca-hidden, beside $#ppromiselanded($cal(D)$, $Gamma$,
$Omega$)$.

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
    & #pbot :: Pi^alpha && "dive into a virtual bottom or a dead borrow" \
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
$#pbot$ (which also enters the value retained by a dead borrow), and type-variable traversal $#pvar$.

A DMB/DSB without a value has no value-level child and cannot be entered; such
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
      name: [Read-CyclicMutableBorrow],
      $#jreadty($v_c$, $Pi$, $v'$)$,
      $#jreadty(
        $(#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$))$,
        $#pcycle :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-PinnedMutableBorrow],
      $#jreadty($v_c$, $Pi$, $v'$)$,
      $#jreadty(
        $(#avpmb($ell$, $alpha_0$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_c$, $v_c$))$,
        $* :: Pi$, $v'$)$,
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
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Read-DeadMutableBorrow],
      $#jreadty($v$, $Pi$, $v'$)$,
      $#jreadty($(#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#psome($v$)$))$, $#pbot :: Pi$, $v'$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Read-DeadSharedBorrow],
      $#jreadty($v$, $Pi$, $v'$)$,
      $#jreadty($(#avdsb($alpha^?$, $tau_0$, $tau$, $#psome($v$)$))$, $#pbot :: Pi$, $v'$)$,
    ) $),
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
      $#jreadty($(#ov($v_i$))$, $.i :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldAdt],
      $#jreadty($upsilon_f$, $Pi$, $v'$)$,
      $#jreadty($(#avadt($Tau$, $n$, $#kw("cons")$, $(#ov($alpha^?$), theta_0)^?$, $#ov($tau$)$, $#ov($upsilon_f$)$, $#ov($eta$)$, $zeta^?$, $phi$))$, $.f :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldVariants],
      $#jreadty($upsilon_f$, $Pi$, $v'$)$,
      $#jreadty($(#avvariants($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_f$)$, $V$))$, $.f :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-IfThenElse],
      $#jreadty($v$, $Pi$, $v'$)$,
      $#jreadty($#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$, $#pif :: Pi$, $v'$)$,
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
      $#jwritety($v$, $Pi$, $v_"new"$, $v'$)$,
      $#jwrite($Omega$, $#tpath($i$, $Pi$)$, $v_"new"$,
        $#eupdate($Omega$, $i$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [Write-Empty],
      $$,
      $#jwritety($v$, $#pempty$, $v_"new"$, $v_"new"$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Write-Var],
      $#jwritety($v$, $Pi$, $v_"new"$, $v'$)$,
      $#jwritety($#avvar($a$, $v$)$, $#pvar :: Pi$, $v_"new"$,
        $#avvar($a$, $v'$)$)$,
    ) $),
    $ #nrule(
      name: [Write-DerefBox],
      $#jwritety($v$, $Pi$, $v_"new"$, $v'$)$,
      $#jwritety($(#avbox($v$))$, $* :: Pi$, $v_"new"$, $#avbox($v'$)$)$,
    ) $,
    [],
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Write-MutableBorrow],
      $#jwritety($v_"cur"$, $Pi$, $v_"new"$, $v'_"cur"$)$,
      $#jwritety(
        $(#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v_"cur"$))$,
        $* :: Pi$, $v_"new"$,
        $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v'_"cur"$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Write-CyclicMutableBorrow],
      $#jwritety($v_"cur"$, $Pi$, $v_"new"$, $v'_"cur"$)$,
      $#jwritety(
        $(#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_"cur"$))$,
        $#pcycle :: Pi$, $v_"new"$,
        $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v'_"cur"$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Write-PinnedMutableBorrow],
      $#jwritety($v_"cur"$, $Pi$, $v_"new"$, $v'_"cur"$)$,
      $#jwritety(
        $(#avpmb($ell$, $alpha_0$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_c$, $v_"cur"$))$,
        $* :: Pi$, $v_"new"$,
        $#avpmb($ell$, $alpha_0$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_c$, $v'_"cur"$)$)$,
    ) $),
    $ #nrule(
      name: [Write-VirtualMutableLoan],
      $#jwritety($v$, $Pi$, $v_"new"$, $v'$)$,
      $#jwritety(
        $(#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$))$,
        $#ploan :: Pi$, $v_"new"$,
        $#avvml($alpha_0$, $alpha$, $v'$, $tau_f$, $tau_s$)$)$,
    ) $,
    $ #nrule(
      name: [Write-FakeMutableLoan],
      $#jwritety($v$, $Pi$, $v_"new"$, $v'$)$,
      $#jwritety($(#avfml($alpha^?$, $v$))$,
        $#ploan :: Pi$, $v_"new"$, $#avfml($alpha^?$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [Write-VirtualBottom],
      $#jwritety($v$, $Pi$, $v_"new"$, $v'$)$,
      $#jwritety($(#avbot($v$, $tau$))$, $#pbot :: Pi$, $v_"new"$, $#avbot($v'$, $tau$)$)$,
    ) $,
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Write-DeadMutableBorrow],
      $#jwritety($v$, $Pi$, $v_"new"$, $v'$)$,
      $#jwritety($(#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#psome($v$)$))$, $#pbot :: Pi$, $v_"new"$,
        $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#psome($v'$)$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Write-DeadSharedBorrow],
      $#jwritety($v$, $Pi$, $v_"new"$, $v'$)$,
      $#jwritety($(#avdsb($alpha^?$, $tau_0$, $tau$, $#psome($v$)$))$, $#pbot :: Pi$, $v_"new"$,
        $#avdsb($alpha^?$, $tau_0$, $tau$, $#psome($v'$)$)$)$,
    ) $),
    $ #nrule(
      name: [Write-SharedLoan],
      $#jwritety($v$, $Pi$, $v_"new"$, $v'$)$,
      $#jwritety($(#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$))$,
        $#ploan :: Pi$, $v_"new"$, $#avsl($#kw("vis")$, $ell$, $alpha^?$, $v'$)$)$,
    ) $,
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Write-ActivatedReservedBorrow],
      $#jwritety($v_b$, $Pi$, $v_"new"$, $v'_b$)$,
      $#jwritety($#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)$,
        $#ploan :: Pi$, $v_"new"$,
        $#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v'_b$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Write-ReservedLoan],
      $#jwritety($v_c$, $Pi$, $v_"new"$, $v'_c$)$,
      $#jwritety(
        $#avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
          $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$, $#ploan :: Pi$, $v_"new"$,
        $#avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v'_c$,
          $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Write-ActivatedReservedLoan],
      $#jwritety($v_l$, $Pi$, $v_"new"$, $v'_l$)$,
      $#jwritety($#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$)$,
        $#ploan :: Pi$, $v_"new"$,
        $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v'_l$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Write-CyclicReservedLoan],
      $#jwritety($v_c$, $Pi$, $v_"new"$, $v'_c$)$,
      $#jwritety(
        $#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$,
        $#ploan :: Pi$, $v_"new"$,
        $#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v'_c$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Write-FieldTuple],
      $#jwritety($v_i$, $Pi$, $v_"new"$, $v'$)$,
      $#jwritety($(#ov($v_i$))$, $.i :: Pi$, $v_"new"$, $(v_0, ..., v', ..., v_m)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Write-FieldAdt],
      $#jwritety($upsilon_f$, $Pi$, $v_"new"$, $upsilon'$)$,
      $#jwritety($(#avadt($Tau$, $n$, $#kw("cons")$, $(#ov($alpha^?$), theta_0)^?$, $#ov($tau$)$, $#ov($upsilon_f$)$, $#ov($eta$)$, $zeta^?$, $phi$))$, $.f :: Pi$, $v_"new"$,
        $(#avadt($Tau$, $n$, $#kw("cons")$, $(#ov($alpha^?$), theta_0)^?$, $#ov($tau$)$,
          $(upsilon_0, ..., upsilon', ..., upsilon_m)$, $#ov($eta$)$, $zeta^?$, $phi$))$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Write-FieldVariants],
      $#jwritety($upsilon_f$, $Pi$, $v_"new"$, $upsilon'$)$,
      $#jwritety($(#avvariants($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_f$)$, $V$))$, $.f :: Pi$, $v_"new"$,
        $(#avvariants($Tau$, $n$, $#ov($tau$)$, $(upsilon_0, ..., upsilon', ..., upsilon_m)$, $V$))$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Write-IfThenElse],
      $#jwritety($v$, $Pi$, $v_"new"$, $v'$)$,
      $#jwritety($#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$, $#pif :: Pi$, $v_"new"$,
        $#avite($s$, $b$, $v'$, $tau_(i,0)$, $tau$)$)$,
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
      $#jplaceval($#lhext($Gamma$, $Omega$)$, $Omega$, $#tpath($i$, $#pempty$)$, $v$, $P$, $k$, $w$, $pi$)$,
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
      $#jplaceval($Gamma$, $Omega$, $pi$, $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$,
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
      name: [PlaceProj-Deref-PinnedMutableBorrow],
      $k = #kimmut
        quad or (exists gamma, k = #kderef($gamma$)
          and Gamma tack.r gamma <= alpha_0)$,
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [*]$,
        $v_c$, $P$, $k$, $v'$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$,
        $(#avpmb($ell$, $alpha_0$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_c$, $v_c$))$,
        $* :: P$, $k$, $v'$, $pi'$)$,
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
      $#jread($Omega$, $pi_b$, $#avcmb($ell$, $Alpha_c$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$)$,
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
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [PlaceProj-Enter-DeadMutableBorrow],
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [pbot]$,
        $v$, $P$, $k$, $v'$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$, $(#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#psome($v$)$))$,
        $P$, $k$, $v'$, $pi'$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [PlaceProj-Enter-DeadSharedBorrow],
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [pbot]$,
        $v$, $P$, $k$, $v'$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$, $(#avdsb($alpha^?$, $tau_0$, $tau$, $#psome($v$)$))$,
        $P$, $k$, $v'$, $pi'$)$,
    ) $),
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
          $(#ov($alpha^?$), theta_0)^?$, $#ov($tau$)$, $#ov($upsilon_f$)$, $#ov($eta$)$, $zeta^?$, $phi$))$,
        $#pconsfield($Tau$, $n$, $f$) :: P$, $k$, $v'$, $pi'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Field-Variants],
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [.f]$,
        $upsilon_f$, $P$, $k$, $v'$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$, $(#avvariants($Tau$, $n$, $#ov($tau$)$,
          $#ov($upsilon_f$)$, $V$))$,
        $#pconsfield($Tau$, $n$, $f$) :: P$, $k$, $v'$, $pi'$)$,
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
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi$, $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$,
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
      name: [OuterLoans-Deref-PinnedMutableBorrow],
      $#jouterloans($Gamma$, $Omega$, $#plftfilter($Gamma$, $alpha_0$, $Alpha$)$,
        $pi pconcat [*]$, $v$, $P$, $Alpha'$, $pi'$)$,
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi$,
        $(#avpmb($ell$, $alpha_0$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_c$, $v$))$, $* :: P$,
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
      $#jread($Omega$, $pi_b$, $#avcmb($ell$, $Alpha_c$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$)$,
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
    $ #nrule(
      name: [OuterLoans-Enter-VirtualBottom],
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi pconcat [pbot]$, $v$, $P$,
        $Alpha'$, $pi'$)$,
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi$, $(#avbot($v$, $tau$))$, $P$,
        $Alpha'$, $pi'$)$,
    ) $,
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [OuterLoans-Enter-DeadMutableBorrow],
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi pconcat [pbot]$, $v$, $P$,
        $Alpha'$, $pi'$)$,
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi$, $(#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#psome($v$)$))$, $P$,
        $Alpha'$, $pi'$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [OuterLoans-Enter-DeadSharedBorrow],
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi pconcat [pbot]$, $v$, $P$,
        $Alpha'$, $pi'$)$,
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi$, $(#avdsb($alpha^?$, $tau_0$, $tau$, $#psome($v$)$))$, $P$,
        $Alpha'$, $pi'$)$,
    ) $),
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
        $(#avadt($Tau$, $n$, $#kw("cons")$, $(#ov($alpha^?$), theta_0)^?$, $#ov($tau$)$,
          $#ov($upsilon_f$)$, $#ov($eta$)$, $zeta^?$, $phi$))$, $#pconsfield($Tau$, $n$, $f$) :: P$, $Alpha'$, $pi'$)$,
    ) $,
    $ #nrule(
      name: [OuterLoans-Field-Variants],
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi pconcat [.f]$, $upsilon_f$, $P$,
        $Alpha'$, $pi'$)$,
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi$,
        $(#avvariants($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_f$)$, $V$))$,
        $#pconsfield($Tau$, $n$, $f$) :: P$, $Alpha'$, $pi'$)$,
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
    $ #tobc($(#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v^?$))$) $,
      $::=$, $ #tmutb($alpha^?$, $tau_p$, $tau_c$) $,
    $ #tobc($(#avcml($#lltrue$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$))$) $,
      $::=$, $ #tmutl($alpha^?$, $#platest($tau_f$, $tau_s$)$) $,
    $ #tobc($(#avcml($#llfalse$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$))$) $,
      $::=$, $ #platest($tau_f$, $tau_s$) $,
    $ #tobc($(#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$))$) $,
      $::=$, $ #tmutb($alpha^?$, $tau_p$, $tau_c$) $,
    $ #tobc($(#avpmb($ell$, $alpha_0$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_c$, $v_c$))$) $,
      $::=$, $ #tmutb($beta^?$, $tau_p$, $tau_c$) $,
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
    $ #tobc($(#avdsb($alpha^?$, $tau_0$, $tau$, $v^?$))$) $,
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
    $ #tobc($(#avadt($Tau$, $n$, $#lltrue$, $(#ov($alpha^?$), theta_0)^?$,
        $#ov($tau$)$, $#ov($upsilon_i$)$, $#ov($eta$)$, $zeta^?$, $phi$))$) $,
      $::=$, $ #tcons($Tau$, $n$, $#ov($tau$)$, $#ov($#tobc($upsilon_i$)$)$) $,
    $ #tobc($(#avadt($Tau$, $n$, $#llfalse$, $(#psome($(#ov($alpha^?$), theta_0)$))$,
        $#ov($tau$)$, $#ov($upsilon$)$, $#ov($eta$)$, $zeta^?$, $phi$))$) $,
      $::=$, $ #tadt($Tau$, $#ov($alpha^?$)$, $#ov($tau$)$) $,
    $ #tobc($(#avadt($Tau$, $n$, $#llfalse$, $#pnone$,
        $#ov($tau$)$, $#ov($upsilon$)$, $#ov($eta$)$, $zeta^?$, $phi$))$) $,
      $::=$, $ #tadt($Tau$, $[]$, $#ov($tau$)$) $,
    $ #tobc($(#avvariants($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_i$)$, $V$))$) $,
      $::=$, $ #tvariantsset($Tau$, $#ov($tau$)$, $#ov($#vlookup($V$, $m$)$), C_n #ov($#tobc($upsilon_i$)$)$) $,
    $ #tobc($(#avbot($v^?$, $tau$))$) $, $::=$, $ #tbot($tau$) $,
    $ #tobc($(#avfnptr($f$, $#ov($tau$)$, $tau_"fn"$, $tau_("fn",0)$))$) $, $::=$, $ tau_"fn" $,
    $ #tobc($(#avite($s$, $#lltrue$, $v$, $tau_(i,0)$, $tau$))$) $, $::=$,
      $#tite($s$, $#tobc($v$)$, $tau$)$,
    $ #tobc($(#avite($s$, $#llfalse$, $v$, $tau_(i,0)$, $tau$))$) $, $::=$,
      $#tite($s$, $tau$, $#tobc($v$)$)$,
  )
],
  caption: [Conversion from #llbca values to BC types],
)
]

Sequences of values are converted pointwise. The hidden list and the fold anchor of an ADT value
are erased.

*Definition (shared core view):*
$#psharedcore($v$)$ is the BC type giving the shared view of $v$ fixed when
its borrows were created: borrows use their initial lifetime and pinned initial
views, loans their initial lifetime and base future type, wrappers that are
invisible to BC are transparent, a folded value with hidden lifetimes or a fold anchor stays
folded, and a set of variants is seen as its actual constructor.
#[
  #show math.equation: set block(breakable: true)
$
#psharedcore($#avlit($#pnone$, $(b, l i t)$)$) &::= l i t \
#psharedcore($#avlit($#psome($(s, #kw("vis"))$)$, $(b, l i t)$)$) &::= #tsymb($s$, $l i t$) \
#psharedcore($#avvar($a$, $v$)$) &::= a \
#psharedcore($(#ov($v_i$))$) &::= (#ov($#psharedcore($v_i$)$)) \
#psharedcore($#avbox($v$)$) &::= #tbox($#psharedcore($v$)$) \
#psharedcore($#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v_c$)$) &::=
  #tmutb($alpha_0$, $tau_(p,0)$, $#psharedcore($v_c$)$) \
#psharedcore($#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#pnone$)$) &::=
  #tmutb($alpha^?$, $tau_(p,0)$, $tau_(c,0)$) \
#psharedcore($#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#psome($v$)$)$) &::=
  #psharedcore($v$) \
#psharedcore($#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$) &::=
  #tmutb($alpha^?$, $tau_(p,0)$, $tau_(c,0)$) \
#psharedcore($#avpmb($ell$, $alpha_0$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_c$, $v_c$)$) &::=
  #tmutb($alpha_0$, $tau_(p,0)$, $#psharedcore($v_c$)$) \
#psharedcore($#avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$) &::= #tshrb($alpha_0$, $tau_0$) \
#psharedcore($#avdsb($alpha^?$, $tau_0$, $tau$, $#pnone$)$) &::= #tshrb($alpha^?$, $tau_0$) \
#psharedcore($#avdsb($alpha^?$, $tau_0$, $tau$, $#psome($v$)$)$) &::= #psharedcore($v$) \
#psharedcore($#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$) &::=
  #tmutl($alpha_0$, $tau_f$) \
#psharedcore($#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$) &::= tau_f \
#psharedcore($#avrb($#kw("res")$, $ell$, $alpha_0$, $alpha$, $tau_p$, $tau_s$,
    $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$)$) &::=
  #tresb($alpha_0$, $tau_p$, $beta_0$, $tau_(f,0)$) \
#psharedcore($#avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$)$) &::=
  #tmutb($beta_0$, $tau_(f,0)$, $tau_p$) \
#psharedcore($#avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
    $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$) &::=
  #tresl($alpha_0$, $tau_p$, $#psharedcore($v_c$)$, $beta_0$, $tau_f$) \
#psharedcore($#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$) &::=
  #tmutl($beta_0$, $tau_f$) \
#psharedcore($#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$) &::= #psharedcore($v$) \
#psharedcore($#avfml($alpha^?$, $v$)$) &::= #psharedcore($v$) \
#psharedcore($#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$)$) &::= #psharedcore($v$) \
#psharedcore($#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v$)$) &::= #psharedcore($v$) \
#psharedcore($#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v$)$) &::= #psharedcore($v$) \
#psharedcore($#avadt($Tau$, $n$, $#llfalse$, $(#psome($(#ov($alpha^?$), theta_0)$))$, $#ov($tau$)$, $#ov($upsilon_i$)$, $#ov($eta$)$, $zeta^?$, $phi$)$) &::=
  theta_0 quad "if" #ov($eta$) != [] "or" zeta^? != emptyset \
#psharedcore($#avadt($Tau$, $n$, $#kw("cons")$, $(#ov($alpha^?$), theta_0)^?$, $#ov($tau$)$, $#ov($upsilon_i$)$, $#ov($eta$)$, $zeta^?$, $phi$)$) &::=
  #tcons($Tau$, $n$, $#ov($tau$)$, $#ov($#psharedcore($upsilon_i$)$)$) quad "otherwise" \
#psharedcore($#avvariants($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_i$)$, $V$)$) &::=
  #tcons($Tau$, $n$, $#ov($tau$)$, $#ov($#psharedcore($upsilon_i$)$)$) \
#psharedcore($#avbot($#pnone$, $tau$)$) &::= #tbot($tau$) \
#psharedcore($#avbot($#psome($v$)$, $tau$)$) &::= #psharedcore($v$) \
#psharedcore($#avfnptr($f$, $#ov($tau$)$, $tau_"fn"$, $tau_("fn",0)$)$) &::= tau_("fn",0) \
#psharedcore($#avite($s$, $#lltrue$, $v$, $tau_(i,0)$, $tau$)$) &::= #tite($s$, $#psharedcore($v$)$, $tau_(i,0)$) \
#psharedcore($#avite($s$, $#llfalse$, $v$, $tau_(i,0)$, $tau$)$) &::= #tite($s$, $tau_(i,0)$, $#psharedcore($v$)$)
$
]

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
    &::= #tite($sigma(s)$, $sigma(tau_0)$, $sigma(tau_1)$) \
  #tsubst($sigma$, $#tvariants($Tau$, $#ov($tau$)$, $#vlookup($V$, $n$)$)$)
    &::= #tvariants($Tau$, $#ov($tau$)$, $sigma(#vlookup($V$, $n$))$).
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
    $& #jallvalid($Gamma$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#pnone$)$) \
    & quad ::= #plftvalid($Gamma$, $alpha^?$)
      and #jallvalid($Gamma$, $tau_(p,0)$) and #jallvalid($Gamma$, $tau_p$) \
    & quad and #jallvalid($Gamma$, $tau_(c,0)$) and #jallvalid($Gamma$, $tau_c$)$,
    $& #jallvalid($Gamma$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#psome($v$)$)$) \
    & quad ::= #plftvalid($Gamma$, $alpha^?$)
      and #jallvalid($Gamma$, $tau_(p,0)$) and #jallvalid($Gamma$, $tau_p$) \
    & quad and #jallvalid($Gamma$, $tau_(c,0)$) and #jallvalid($Gamma$, $tau_c$)
      and #jallvalid($Gamma$, $v$)$,
    $& #jallvalid($Gamma$,
      $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $(#ov($tau_f^i$))$)$) \
    & quad ::= #plftvalid($Gamma$, $alpha^?$) and (forall gamma^? in Alpha_c, #plftvalid($Gamma$, $gamma^?$)) and #jallvalid($Gamma$, $tau_f$)
      and forall i. #jallvalid($Gamma$, $tau_f^i$)$,
    $& #jallvalid($Gamma$, $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$) \
    & quad ::= #plftvalid($Gamma$, $alpha^?$) and (forall gamma^? in Alpha_c, #plftvalid($Gamma$, $gamma^?$))
      and #jallvalid($Gamma$, $tau_(p,0)$) and #jallvalid($Gamma$, $tau_p$) \
    & quad and #jallvalid($Gamma$, $tau_(c,0)$) and #jallvalid($Gamma$, $tau_c$)
      and #jallvalid($Gamma$, $v_c$)$,
    $& #jallvalid($Gamma$, $#avpmb($ell$, $alpha_0$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_c$, $v_c$)$) \
    & quad ::= #jlftlive($Gamma$, $alpha_0$) and #plftvalid($Gamma$, $beta^?$) and #jallvalid($Gamma$, $tau_(p,0)$)
      and #jallvalid($Gamma$, $tau_p$) \
    & quad and #jallvalid($Gamma$, $tau_c$) and #jallvalid($Gamma$, $v_c$)$,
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
    $& #jallvalid($Gamma$, $#avdsb($alpha^?$, $tau_0$, $tau$, $#pnone$)$) \
    & quad ::= #plftvalid($Gamma$, $alpha^?$) and #jallvalid($Gamma$, $tau_0$)
      and #jallvalid($Gamma$, $tau$)$,
    $& #jallvalid($Gamma$, $#avdsb($alpha^?$, $tau_0$, $tau$, $#psome($v$)$)$) \
    & quad ::= #plftvalid($Gamma$, $alpha^?$) and #jallvalid($Gamma$, $tau_0$)
      and #jallvalid($Gamma$, $tau$) and #jallvalid($Gamma$, $v$)$,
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
    $& #jallvalid($Gamma$, $#avfnptr($f$, $#ov($tau_j$)$, $tau_"fn"$, $tau_("fn",0)$)$) \
    & quad ::= (forall j. #jallvalid($Gamma$, $tau_j$))
      and #jallvalid($Gamma$, $tau_"fn"$) and #jallvalid($Gamma$, $tau_("fn",0)$)$,
    $& #jallvalid($Gamma$, avadt($Tau$, $n$, $#kw("cons")$, $#pnone$, $#ov($tau$)$, $#ov($upsilon_k$)$, $#ov($eta$)$, $zeta^?$, $phi$)) \
    & quad ::= #plftvalid($Gamma$, $zeta^?$)
      and forall k. #jallvalid($Gamma$, $upsilon_k$)$,
    $& #jallvalid($Gamma$, avadt($Tau$, $n$, $#kw("cons")$, $(#psome($(#ov($alpha^?_i$), theta_0)$))$, $#ov($tau_j$)$, $#ov($upsilon_k$)$, $#ov($eta$)$, $zeta^?$, $phi$)) \
    & quad ::= (forall i. #plftvalid($Gamma$, $alpha^?_i$))
      and (forall j. #jallvalid($Gamma$, $tau_j$)) and #jallvalid($Gamma$, $theta_0$) \
    & quad and #plftvalid($Gamma$, $zeta^?$) and forall k. #jallvalid($Gamma$, $upsilon_k$).$,
    $& #jallvalid($Gamma$, $#avvariants($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_k$)$, $V$)$) \
    & quad ::= (forall k. #jallvalid($Gamma$, $upsilon_k$))
      and #jallvalid($Gamma$, $#tvariants($Tau$, $#ov($tau$)$, $#vlookup($V$, $m$)$)$)$,
    $#jallvalid($Gamma$, $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$)
      ::= #jallvalid($Gamma$, $v$) and #jallvalid($Gamma$, $tau_(i,0)$)
      and #jallvalid($Gamma$, $tau$)$,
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
    #jallvalid($#lhext($Gamma$, $Omega$)$, $v$).
$

*Definition (frozen values):*\
$#pvaluefrozen($Gamma$, $v$)$ (resp. $#ptypefrozen($Gamma$, $tau$)$) states that every
lifetime inspected in the #llbca value $v$ (resp. the BC type $tau$) is frozen in $Gamma$;
$alpha^? in Gamma.#kw("frozen")$ fails for $alpha^? = emptyset$, and a bound lifetime is read as $emptyset$.
As for $#jallvalid($Gamma$, $tau$)$, layout annotations and the lifetimes of hidden shared loans are
ignored; cyclic mutable loans and pinned mutable borrows are never frozen.
$
  #ptypefrozen($Gamma$, $tau_"lit"$) &::= top \
  #ptypefrozen($Gamma$, $a$) &::= top \
  #ptypefrozen($Gamma$, $(#ov($tau_i$))$)
    &::= forall i. #ptypefrozen($Gamma$, $tau_i$) \
  #ptypefrozen($Gamma$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)
    &::= alpha^? in Gamma.#kw("frozen")
      and #ptypefrozen($Gamma$, $tau_p$) and #ptypefrozen($Gamma$, $tau_c$) \
  #ptypefrozen($Gamma$, $#tshrb($alpha^?$, $tau$)$)
    &::= alpha^? in Gamma.#kw("frozen") and #ptypefrozen($Gamma$, $tau$) \
  #ptypefrozen($Gamma$, $#tmutl($alpha^?$, $tau$)$)
    &::= alpha^? in Gamma.#kw("frozen") and #ptypefrozen($Gamma$, $tau$) \
  #ptypefrozen($Gamma$, $#tshrl($alpha^?$, $tau$)$)
    &::= alpha^? in Gamma.#kw("frozen") and #ptypefrozen($Gamma$, $tau$) \
  #ptypefrozen($Gamma$, $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$)
    &::= alpha^? in Gamma.#kw("frozen") and beta^? in Gamma.#kw("frozen") \
    &quad and #ptypefrozen($Gamma$, $tau_p$) and #ptypefrozen($Gamma$, $tau_f$) \
  #ptypefrozen($Gamma$, $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$)
    &::= alpha^? in Gamma.#kw("frozen") and beta^? in Gamma.#kw("frozen") \
    &quad and #ptypefrozen($Gamma$, $tau_p$) and #ptypefrozen($Gamma$, $tau_c$)
      and #ptypefrozen($Gamma$, $tau_f$) \
  #ptypefrozen($Gamma$, $#tbox($tau$)$) &::= #ptypefrozen($Gamma$, $tau$) \
  #ptypefrozen($Gamma$, $#tadt[$Tau$][$#ov($alpha^?_i$)$][$#ov($tau_j$)$]$)
    &::= (forall i. alpha^?_i in Gamma.#kw("frozen"))
      and forall j. #ptypefrozen($Gamma$, $tau_j$) \
  #ptypefrozen($Gamma$,
      $#tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_k$)$)$)
    &::= forall k. #ptypefrozen($Gamma$, $upsilon_k$) \
  #ptypefrozen($Gamma$, $#tbot($tau$)$) &::= top \
  #ptypefrozen($Gamma$, $#tsymb($s$, $tau_"lit"$)$) &::= top \
  #ptypefrozen($Gamma$, $#tite($s$, $tau_0$, $tau_1$)$)
    &::= #ptypefrozen($Gamma$, $tau_0$) and #ptypefrozen($Gamma$, $tau_1$)
$
$
  & #ptypefrozen($Gamma$, $#tfnptr($n$, $cal(C)$, $#ov($tau_i$)$, $tau$)$) ::= exists #ov($beta$). \
  & quad #pfreshv($n$, $#ov($beta$)$,
        $#plfts($Gamma$) union #plfts($#tfnptr($n$, $cal(C)$, $#ov($tau_i$)$, $tau$)$)$)
    and #pclosed($#topen($#ov($beta$)$, $cal(C)$)$) \
  & quad and (forall alpha in #plfts($#topen($#ov($beta$)$, $cal(C)$)$). thin alpha in (#laddfrozenv($Gamma$, $#ov($beta$)$)).#kw("frozen")) \
  & quad and (forall i. #ptypefrozen($#laddfrozenv($Gamma$, $#ov($beta$)$)$, $#topen($#ov($beta$)$, $tau_i$)$)) \
  & quad and #ptypefrozen($#laddfrozenv($Gamma$, $#ov($beta$)$)$, $#topen($#ov($beta$)$, $tau$)$)
$
where $#laddfrozenv($Gamma$, $#ov($beta$)$)$ adds $#ov($beta$)$ to $Gamma$ as live and frozen
lifetimes (they are instantiated with frozen lifetimes when the pointer is called).

#block(breakable: true,
  grid(
    columns: 1,
    align: left,
    row-gutter: 1em,
    $#pvaluefrozen($Gamma$, $#avlit($(s, #kw("vis"))^?$, $v_"lit"$)$) ::= top$,
    $#pvaluefrozen($Gamma$, $#avvar($a$, $v$)$) ::= #pvaluefrozen($Gamma$, $v$)$,
    $#pvaluefrozen($Gamma$, $(#ov($v_i$))$)
      ::= forall i. #pvaluefrozen($Gamma$, $v_i$)$,
    $& #pvaluefrozen($Gamma$,
      $#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$) \
    & quad ::= alpha_0 in Gamma.#kw("frozen") and alpha in Gamma.#kw("frozen")
      and #ptypefrozen($Gamma$, $tau_f$)
      and forall tau in tau_s, #ptypefrozen($Gamma$, $tau$)$,
    $& #pvaluefrozen($Gamma$, $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v_c$)$) \
    & quad ::= alpha_0 in Gamma.#kw("frozen") and alpha^? in Gamma.#kw("frozen")
      and #ptypefrozen($Gamma$, $tau_(p,0)$) \
    & quad and #ptypefrozen($Gamma$, $tau_p$) and #pvaluefrozen($Gamma$, $v_c$)$,
    $& #pvaluefrozen($Gamma$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#pnone$)$) \
    & quad ::= alpha^? in Gamma.#kw("frozen")
      and #ptypefrozen($Gamma$, $tau_(p,0)$) and #ptypefrozen($Gamma$, $tau_p$) \
    & quad and #ptypefrozen($Gamma$, $tau_(c,0)$) and #ptypefrozen($Gamma$, $tau_c$)$,
    $& #pvaluefrozen($Gamma$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#psome($v$)$)$) \
    & quad ::= alpha^? in Gamma.#kw("frozen")
      and #ptypefrozen($Gamma$, $tau_(p,0)$) and #ptypefrozen($Gamma$, $tau_p$) \
    & quad and #ptypefrozen($Gamma$, $tau_(c,0)$) and #ptypefrozen($Gamma$, $tau_c$)
      and #pvaluefrozen($Gamma$, $v$)$,
    $#pvaluefrozen($Gamma$,
      $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$) ::= bot$,
    $& #pvaluefrozen($Gamma$, $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$) \
    & quad ::= alpha^? in Gamma.#kw("frozen")
      and #ptypefrozen($Gamma$, $tau_(p,0)$) and #ptypefrozen($Gamma$, $tau_p$) \
    & quad and #ptypefrozen($Gamma$, $tau_(c,0)$) and #ptypefrozen($Gamma$, $tau_c$)
      and #pvaluefrozen($Gamma$, $v_c$)$,
    $& #pvaluefrozen($Gamma$, $#avpmb($ell$, $alpha_0$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_c$, $v_c$)$) \
    & quad ::= emptyset in Gamma.#kw("frozen") and #ptypefrozen($Gamma$, $tau_(p,0)$)
      and #ptypefrozen($Gamma$, $tau_p$) \
    & quad and #ptypefrozen($Gamma$, $tau_c$) and #pvaluefrozen($Gamma$, $v_c$)$,
    $& #pvaluefrozen($Gamma$,
      $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$) \
    & quad ::= alpha_0 in Gamma.#kw("frozen") and alpha in Gamma.#kw("frozen")
      and #pvaluefrozen($Gamma$, $v$) and #ptypefrozen($Gamma$, $tau_f$)
      and forall tau in tau_s, #ptypefrozen($Gamma$, $tau$)$,
    $#pvaluefrozen($Gamma$, $#avfml($alpha^?$, $v$)$)
      ::= alpha^? in Gamma.#kw("frozen") and #pvaluefrozen($Gamma$, $v$)$,
    $& #pvaluefrozen($Gamma$, $#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$)$) \
    & quad ::= (#kw("vis") = #kw("false") or alpha^? in Gamma.#kw("frozen"))
      and #pvaluefrozen($Gamma$, $v$)$,
    $& #pvaluefrozen($Gamma$,
      $#avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$) \
    & quad ::= alpha_0 in Gamma.#kw("frozen") and #ptypefrozen($Gamma$, $tau_0$)
      and alpha^? in Gamma.#kw("frozen") and #ptypefrozen($Gamma$, $tau$)$,
    $& #pvaluefrozen($Gamma$, $#avdsb($alpha^?$, $tau_0$, $tau$, $#pnone$)$) \
    & quad ::= alpha^? in Gamma.#kw("frozen") and #ptypefrozen($Gamma$, $tau_0$)
      and #ptypefrozen($Gamma$, $tau$)$,
    $& #pvaluefrozen($Gamma$, $#avdsb($alpha^?$, $tau_0$, $tau$, $#psome($v$)$)$) \
    & quad ::= alpha^? in Gamma.#kw("frozen") and #ptypefrozen($Gamma$, $tau_0$)
      and #ptypefrozen($Gamma$, $tau$) and #pvaluefrozen($Gamma$, $v$)$,
    $& #pvaluefrozen($Gamma$,
      $#avrb($#kw("res")$, $ell$, $alpha_0$, $alpha$, $tau_p$, $tau_s$,
        $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$)$) \
    &quad ::= alpha_0 in Gamma.#kw("frozen") and alpha in Gamma.#kw("frozen")
      and beta_0 in Gamma.#kw("frozen") and beta^? in Gamma.#kw("frozen") \
    &quad and #ptypefrozen($Gamma$, $tau_p$) and #ptypefrozen($Gamma$, $tau_(f,0)$)
      and #ptypefrozen($Gamma$, $tau_f$)
      and forall tau in tau_s, #ptypefrozen($Gamma$, $tau$)$,
    $& #pvaluefrozen($Gamma$,
      $#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)$) \
    &quad ::= alpha^? in Gamma.#kw("frozen") and beta^? in Gamma.#kw("frozen")
      and #pvaluefrozen($Gamma$, $v_b$) \
    &quad and #ptypefrozen($Gamma$, $tau_p$) and #ptypefrozen($Gamma$, $tau_f$)$,
    $& #pvaluefrozen($Gamma$, $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$)$) \
    &quad ::= beta_0 in Gamma.#kw("frozen") and beta^? in Gamma.#kw("frozen")
      and #ptypefrozen($Gamma$, $tau_(f,0)$) and #ptypefrozen($Gamma$, $tau_f$) \
    &quad and #ptypefrozen($Gamma$, $tau_p$)
      and forall tau in tau_s, #ptypefrozen($Gamma$, $tau$)$,
    $& #pvaluefrozen($Gamma$,
      $#avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
        $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$) \
    &quad ::= alpha_0 in Gamma.#kw("frozen") and alpha^? in Gamma.#kw("frozen")
      and beta_0 in Gamma.#kw("frozen") and beta^? in Gamma.#kw("frozen") \
    &quad and #pvaluefrozen($Gamma$, $v_c$) and #ptypefrozen($Gamma$, $tau_p$)
      and #ptypefrozen($Gamma$, $tau_f$)
      and forall tau in tau_s, #ptypefrozen($Gamma$, $tau$)$,
    $& #pvaluefrozen($Gamma$,
      $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$)$) \
    &quad ::= alpha^? in Gamma.#kw("frozen") and beta^? in Gamma.#kw("frozen")
      and #pvaluefrozen($Gamma$, $v_l$) \
    &quad and #ptypefrozen($Gamma$, $tau_p$) and #ptypefrozen($Gamma$, $tau_c$)
      and #ptypefrozen($Gamma$, $tau_f$)$,
    $& #pvaluefrozen($Gamma$,
      $#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$) \
    &quad ::= beta_0 in Gamma.#kw("frozen") and beta in Gamma.#kw("frozen")
      and #pvaluefrozen($Gamma$, $v_c$) and #ptypefrozen($Gamma$, $tau_f$) \
    &quad and forall tau in tau_s, #ptypefrozen($Gamma$, $tau$)$,
    $#pvaluefrozen($Gamma$, $#avbox($v$)$) ::= #pvaluefrozen($Gamma$, $v$)$,
    $#pvaluefrozen($Gamma$, $#avbot($#pnone$, $tau$)$) ::= top$,
    $#pvaluefrozen($Gamma$, $#avbot($#psome($v$)$, $tau$)$)
      ::= #pvaluefrozen($Gamma$, $v$)$,
    $& #pvaluefrozen($Gamma$, $#avfnptr($f$, $#ov($tau_j$)$, $tau_"fn"$, $tau_("fn",0)$)$) \
    & quad ::= (forall j. #ptypefrozen($Gamma$, $tau_j$))
      and #ptypefrozen($Gamma$, $tau_"fn"$) and #ptypefrozen($Gamma$, $tau_("fn",0)$)$,
    $& #pvaluefrozen($Gamma$, avadt($Tau$, $n$, $#kw("cons")$, $(#ov($alpha^?$), theta_0)^?$, $#ov($tau_j$)$, $#ov($upsilon_k$)$, $#ov($eta$)$, $zeta^?$, $phi$)) \
    & quad ::= (forall k. #pvaluefrozen($Gamma$, $upsilon_k$))
      and (not #kw("cons") arrow.r.double exists #ov($alpha^?_i$), theta'_0. thin
        (#ov($alpha^?$), theta_0)^? = #psome($(#ov($alpha^?_i$), theta'_0)$) \
    & quad quad and (forall i. alpha^?_i in Gamma.#kw("frozen"))
      and (forall j. #ptypefrozen($Gamma$, $tau_j$)) and #ptypefrozen($Gamma$, $theta'_0$))$,
    $& #pvaluefrozen($Gamma$, $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$) \
    & quad ::= #pvaluefrozen($Gamma$, $v$) and #ptypefrozen($Gamma$, $tau_(i,0)$)
      and #ptypefrozen($Gamma$, $tau$)$,
  ),
)

*Definition (forgettable #llbca value):*\
The structural judgement
$#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $v$)$ mirrors BC
forgettability.

*Definition (shared subtyping of an #llbca value as a BC type):*\
The judgement $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v$, $tau$)$ does not
simply delegate the work to BC's shared subtyping.
Live mutable/shared borrows use their stored initial lifetime/type views.
Dead and cyclic mutable/shared borrows use their retained lifetime and their
pinned initial type views; no rule looks up a matching loan.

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
      $cal(D), #tobc($Delta$), Gamma tack.r tau'_p ssubtype tau_(p,0)
        quad cal(D), #tobc($Delta$), Gamma tack.r tau_(c,0) ssubtype tau'_c$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$,
        $#tmutb($beta^?$, $tau'_p$, $tau'_c$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-PinnedMutableBorrow],
      $Gamma tack.r alpha_0 >= beta^?$,
      $#jssubtype($cal(D)$, $#tobc($Delta$)$, $Gamma$, $tau'_p$, $tau_(p,0)$)
        quad #jshared_type($cal(D)$, $Delta$, $Gamma$, $v_c$, $tau'_c$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avpmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_c$, $v_c$)$,
        $#tmutb($beta^?$, $tau'_p$, $tau'_c$)$)$,
    ) $),
    $ #nrule(
      name: [SharedSubtype-DeadMutableBorrow],
      $Gamma tack.r alpha^? >= beta^?$,
      $cal(D), #tobc($Delta$), Gamma tack.r tau'_p ssubtype tau_(p,0)$,
      $cal(D), #tobc($Delta$), Gamma tack.r tau_(c,0) ssubtype tau'_c$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v^?$)$,
        $#tmutb($beta^?$, $tau'_p$, $tau'_c$)$)$,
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
        quad cal(D), #tobc($Delta$), Gamma tack.r tau_0 ssubtype tau'$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avdsb($alpha^?$, $tau_0$, $tau$, $v^?$)$,
        $#tshrb($beta^?$, $tau'$)$)$,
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
      name: [SharedSubtype-ReservedBorrow-Right],
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v$,
        $#tmutb($beta^?$, $tau_f$, $tau_p$)$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-ReservedLoan],
      $Gamma tack.r alpha_0 >= alpha'^? quad Gamma tack.r beta_0 <= beta'^?$,
      $#jcompat($cal(D)$, $tau_p$, $tau'_p$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v_c$, $tau'_c$)$,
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
      $#jcompat($cal(D)$, $tau_p$, $tau'_p$)$,
      $#jssubtype($cal(D)$, $#tobc($Delta$)$, $Gamma$, $tau_c$, $tau'_c$)$,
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
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-FnPtr],
      $tau' = #tfnptr($n$, $cal(C)'$, $#ov($tau'_k$)$, $tau'_"out"$)
        quad cal(D), #tobc($Delta$), Gamma tack.r tau_("fn",0) ssubtype tau'$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avfnptr($f$, $#ov($tau$)$, $tau_"fn"$, $tau_("fn",0)$)$, $tau'$)$,
    ) $),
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
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-DeadMutableBorrow-Enter],
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v$, $tau'$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#psome($v$)$)$, $tau'$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-DeadSharedBorrow-Enter],
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v$, $tau'$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avdsb($alpha^?$, $tau_0$, $tau$, $#psome($v$)$)$, $tau'$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-MutableBorrow-Dead-Right],
      $Gamma tack.r #ldead($alpha^?$)
        quad cal(D) tack.r v ~ #tmutb($alpha^?$, $tau_p$, $tau_c$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-SharedBorrow-Dead-Right],
      $Gamma tack.r #ldead($alpha^?$)
        quad cal(D) tack.r v ~ #tshrb($alpha^?$, $tau$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v$, $#tshrb($alpha^?$, $tau$)$)$,
    ) $),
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
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-Adt],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#ov($alpha'^?_i$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length")$,
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $n < #dfield($T_d$, "constructors").#kw("length")
        quad #dconsexists($T_d$, $n$) = []$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha'^?_i,
        #dat($T_d$, "typeVars", $j$) |-> tau'_j}$,
      $#ov($upsilon_k$).#kw("length") =
        #dcons($T_d$, $n$).#kw("fields").#kw("length")$,
      $forall k. quad #jshared_type($cal(D)$, $Delta$, $Gamma$, $upsilon_k$,
        tsubst($sigma$, dconsfield($T_d$, $n$, $k$)))$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        avadt($Tau$, $n$, $#kw("cons")$, $(#ov($alpha^?$), theta_0)^?$, $#ov($tau_j$)$, $#ov($upsilon_k$)$,
          $[]$, $emptyset$, $phi$),
        $#tadt[$Tau$][$#ov($alpha'^?_i$)$][$#ov($tau'_j$)$]$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-Folded],
      $#ov($eta$) != [] or zeta^? != emptyset$,
      $cal(D), #tobc($Delta$), Gamma tack.r theta_0 ssubtype tau'$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        avadt($Tau$, $n$, $#llfalse$, $(#psome($(#ov($alpha^?$), theta_0)$))$, $#ov($tau$)$, $#ov($upsilon$)$,
          $#ov($eta$)$, $zeta^?$, $phi$),
        $tau'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-Cons],
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $#ov($upsilon_k$).#kw("length") = #ov($mu_k$).#kw("length")$,
      $forall k. quad #jshared_type($cal(D)$, $Delta$, $Gamma$, $upsilon_k$, $mu_k$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        avadt($Tau$, $n$, $#kw("cons")$, $(#ov($alpha^?$), theta_0)^?$, $#ov($tau_j$)$, $#ov($upsilon_k$)$,
          $[]$, $emptyset$, $phi$),
        tcons($Tau$, $n$, $#ov($tau'_j$)$, $#ov($mu_k$)$))$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-Variants],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $V'.#kw("length") = #dfield($T_d$, "constructors").#kw("length")
        quad #vlookup($V'$, $n$) = #psome($#ov($mu_k$)$)$,
      $#ov($upsilon_k$).#kw("length") = #ov($mu_k$).#kw("length")
        quad forall k. quad #jshared_type($cal(D)$, $Delta$, $Gamma$, $upsilon_k$, $mu_k$)$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> emptyset,
        #dat($T_d$, "typeVars", $j$) |-> tau'_j}$,
      $forall m, #ov($mu'_l$). quad m != n and #vlookup($V'$, $m$) = #psome($#ov($mu'_l$)$) arrow.r.double
        #ov($mu'_l$).#kw("length") = #dcons($T_d$, $m$).#kw("fields").#kw("length")$,
      $forall m, #ov($mu'_l$). quad m != n and #vlookup($V'$, $m$) = #psome($#ov($mu'_l$)$) arrow.r.double
        forall l. thin #jcompat($cal(D)$, $#tsubst($sigma$, dconsfield($T_d$, $m$, $l$))$, $mu'_l$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avvariants($Tau$, $n$, $#ov($tau_j$)$, $#ov($upsilon_k$)$, $V$)$,
        $#tvariants($Tau$, $#ov($tau'_j$)$, $#vlookup($V'$, $q$)$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-Cons-Variants],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $V'.#kw("length") = #dfield($T_d$, "constructors").#kw("length")
        quad #vlookup($V'$, $n$) = #psome($#ov($mu_k$)$)$,
      $#ov($upsilon_k$).#kw("length") = #ov($mu_k$).#kw("length")
        quad forall k. quad #jshared_type($cal(D)$, $Delta$, $Gamma$, $upsilon_k$, $mu_k$)$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> emptyset,
        #dat($T_d$, "typeVars", $j$) |-> tau'_j}$,
      $forall m, #ov($mu'_l$). quad m != n and #vlookup($V'$, $m$) = #psome($#ov($mu'_l$)$) arrow.r.double
        #ov($mu'_l$).#kw("length") = #dcons($T_d$, $m$).#kw("fields").#kw("length")$,
      $forall m, #ov($mu'_l$). quad m != n and #vlookup($V'$, $m$) = #psome($#ov($mu'_l$)$) arrow.r.double
        forall l. thin #jcompat($cal(D)$, $#tsubst($sigma$, dconsfield($T_d$, $m$, $l$))$, $mu'_l$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        avadt($Tau$, $n$, $#kw("cons")$, $(#ov($alpha^?$), theta_0)^?$, $#ov($tau_j$)$, $#ov($upsilon_k$)$,
          $[]$, $emptyset$, $phi$),
        $#tvariants($Tau$, $#ov($tau'_j$)$, $#vlookup($V'$, $q$)$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-Variants-Adt],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#ov($alpha'^?_i$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length")$,
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $n < #dfield($T_d$, "constructors").#kw("length")
        quad #dconsexists($T_d$, $n$) = []$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha'^?_i,
        #dat($T_d$, "typeVars", $j$) |-> tau'_j}$,
      $#ov($upsilon_k$).#kw("length") =
        #dcons($T_d$, $n$).#kw("fields").#kw("length")$,
      $forall k. quad #jshared_type($cal(D)$, $Delta$, $Gamma$, $upsilon_k$,
        tsubst($sigma$, dconsfield($T_d$, $n$, $k$)))$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avvariants($Tau$, $n$, $#ov($tau_j$)$, $#ov($upsilon_k$)$, $V$)$,
        $#tadt[$Tau$][$#ov($alpha'^?_i$)$][$#ov($tau'_j$)$]$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-Variants-Cons],
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $#ov($upsilon_k$).#kw("length") = #ov($mu_k$).#kw("length")$,
      $forall k. quad #jshared_type($cal(D)$, $Delta$, $Gamma$, $upsilon_k$, $mu_k$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avvariants($Tau$, $n$, $#ov($tau_j$)$, $#ov($upsilon_k$)$, $V$)$,
        tcons($Tau$, $n$, $#ov($tau'_j$)$, $#ov($mu_k$)$))$,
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
        quad cal(D), #tobc($Delta$), Gamma tack.r tau_(i,0) ssubtype tau'_1$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avite($s$, $#lltrue$, $v$, $tau_(i,0)$, $tau$)$, $#tite($s$, $tau'_0$, $tau'_1$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-IfThenElse-False],
      $cal(D), #tobc($Delta$), Gamma tack.r tau_(i,0) ssubtype tau'_0
        quad #jshared_type($cal(D)$, $Delta$, $Gamma$, $v$, $tau'_1$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avite($s$, $#llfalse$, $v$, $tau_(i,0)$, $tau$)$, $#tite($s$, $tau'_0$, $tau'_1$)$)$,
    ) $),
    ),
    caption: figure.caption(
      position: top,
      [Shared subtyping from #llbca values to BC types],
    ),
  )
]

A folded value with hidden lifetimes or a fold anchor is seen through its pinned initial
header $theta_0$ (SharedSubtype-Folded): no shared view enters its fields.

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
      and #tobc($v'$) = tau
      and (exists Gamma'. thin #jallvalid($Gamma'$, $v'$)) \
  & quad quad and #psubtyped_val_sequence($cal(D)$, $Delta$, $Gamma$, $Alpha$,
      $Lambda union loansOf(v)$, $v'$, $tau_s$, $v_f$).
$
The intermediate values of a sequence are valid in _some_ lifetime context: the
BC types they store are closed outside their layout annotations. They are not constrained otherwise; this is what lets
shared views be transported along the sequence (the view of an intermediate
value is composed with BC shared subtyping, which needs closed types).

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
        $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v^?$)$,
        $#avdmb($beta^?$, $tau_(p,0)$, $tau'_p$, $tau_(c,0)$, $tau'_c$, $v^?$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-DeadMutableBorrow-Value],
      $Gamma tack.r alpha^? >= beta^?$,
      $cal(D), #tobc($Delta$), Gamma, emptyset tack.r tau_p >= tau'_p$,
      $cal(D), #tobc($Delta$), Gamma, emptyset tack.r tau_c <= tau'_c$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$, $w$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("false")$, $w$)
        quad cal(D) tack.r w ~ #tmutb($beta^?$, $tau'_p$, $tau'_c$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#psome($v$)$)$,
        $#avdmb($beta^?$, $tau_(p,0)$, $tau'_p$, $tau_(c,0)$, $tau'_c$, $#psome($w$)$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-CyclicMutableBorrow],
      $Gamma tack.r alpha^? >= beta^?
        quad cal(D), #tobc($Delta$), Gamma, emptyset tack.r tau_p >= tau'_p
        quad cal(D), #tobc($Delta$), Gamma, emptyset tack.r tau_c <= tau'_c$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$,
        $#avcmb($ell$, $Alpha_c$, $beta^?$, $tau_(p,0)$, $tau'_p$, $tau_(c,0)$, $tau'_c$, $v_c$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-PinnedMutableBorrow],
      $Gamma tack.r beta^? >= beta'^?
        quad cal(D), #tobc($Delta$), Gamma, emptyset tack.r tau_p >= tau'_p
        quad cal(D), #tobc($Delta$), Gamma, emptyset tack.r tau_c <= tau'_c$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avpmb($ell$, $alpha_0$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_c$, $v_c$)$,
        $#avpmb($ell$, $alpha_0$, $beta'^?$, $tau_(p,0)$, $tau'_p$, $tau'_c$, $v_c$)$)$,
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
        $#avdsb($alpha^?$, $tau_0$, $tau$, $v^?$)$,
        $#avdsb($beta^?$, $tau_0$, $tau'$, $v^?$)$)$,
    ) $,
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Subtype-DeadSharedBorrow-Value],
      $Gamma tack.r alpha^? >= beta^?
        quad cal(D), #tobc($Delta$), Gamma tack.r tau ssubtype tau'$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$, $w$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("false")$, $w$)
        quad cal(D) tack.r w ~ #tshrb($beta^?$, $tau'$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avdsb($alpha^?$, $tau_0$, $tau$, $#psome($v$)$)$,
        $#avdsb($beta^?$, $tau_0$, $tau'$, $#psome($w$)$)$)$,
    ) $),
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
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Subtype-FnPtr],
      $tau'_"fn" = #tfnptr($n'$, $cal(C)'$, $#ov($tau'$)$, $tau'$)
        quad cal(D), #tobc($Delta$), Gamma, emptyset tack.r tau_"fn" <= tau'_"fn"$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avfnptr($f$, $#ov($tau$)$, $tau_"fn"$, $tau_("fn",0)$)$,
        $#avfnptr($f$, $#ov($tau$)$, $tau'_"fn"$, $tau_("fn",0)$)$)$,
    ) $),
    $ #nrule(
      name: [Subtype-Bot],
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$, $v'$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("false")$, $v'$)$,
      $cal(D) tack.r v' ~ tau_b$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$,
        $#avbot($#psome($v'$)$, $tau_b$)$)$,
    ) $,
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Subtype-MutableBorrow-Dead-Right],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$, $v'$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("false")$, $v'$)$,
      $#jcompat($cal(D)$, $tau_p$, $tau_c$)
        quad cal(D) tack.r v' ~ #tmutb($alpha^?$, $tau_p$, $tau_c$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$,
        $#avdmb($alpha^?$, $tau_p$, $tau_p$, $tau_c$, $tau_c$, $#psome($v'$)$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Subtype-SharedBorrow-Dead-Right],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$, $v'$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("false")$, $v'$)$,
      $cal(D) tack.r v' ~ #tshrb($alpha^?$, $tau$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$,
        $#avdsb($alpha^?$, $tau$, $tau$, $#psome($v'$)$)$)$,
    ) $),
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
      $(#kw("cons") arrow.l.r.double (#ov($alpha^?$), theta_0)^? = #pnone)
        quad (#kw("cons")' arrow.l.r.double (#ov($alpha'^?_i$), theta'_0)^? = #pnone)$,
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $forall #ov($alpha^?$), theta_0, #ov($alpha'^?_i$), theta'_0.
        thin (#ov($alpha^?$), theta_0)^? = #psome($(#ov($alpha^?$), theta_0)$) and
        (#ov($alpha'^?_i$), theta'_0)^? = #psome($(#ov($alpha'^?_i$), theta'_0)$)
        arrow.r.double theta'_0 = theta_0 and #jsubtype($cal(D)$, $#tobc($Delta$)$, $Gamma$, $Alpha$,
          $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau_j$)$]$,
          $#tadt[$Tau$][$#ov($alpha'^?_i$)$][$#ov($tau'_j$)$]$)$,
      $#ov($eta_l$) != [] arrow.r.double not #kw("cons") and not #kw("cons")'
        quad phi' = (phi and not #kw("cons")')
        quad zeta'^? = (#kw("if") #kw("cons")' #kw("then") #pnone #kw("else") zeta^?)$,
      $#kw("cons") != #kw("cons")' arrow.r.double
        exists T_d. thin #dlookup($cal(D)$, $Tau$) = T_d and #dconsexists($T_d$, $n$) = []$,
      $#ov($upsilon_k$).#kw("length") = #ov($upsilon'_k$).#kw("length")$,
      $forall k. quad #jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$,
        $Lambda union loansOf({upsilon_j | j != k})
          union loansOf({upsilon'_j | j < k})$,
        $upsilon_k$, $upsilon'_k$)$,
      $not #kw("cons")' arrow.r.double
       (exists T_d, #ov($alpha'^?_i$), theta'_0. thin (#ov($alpha'^?_i$), theta'_0)^? = #psome($(#ov($alpha'^?_i$), theta'_0)$) \
       quad and (#kw("cons") arrow.r.double theta'_0 = #tadt[$Tau$][$#ov($alpha'^?_i$)$][$#ov($tau'_j$)$])
       and #dlookup($cal(D)$, $Tau$) = T_d and \
       quad #ov($alpha'^?_i$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length")
       and n < #dfield($T_d$, "constructors").#kw("length") and \
       quad #ov($eta_l$).#kw("length") = #dconsexists($T_d$, $n$).#kw("length") and \
       quad #kw("let") thin sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha'^?_i,
         #dat($T_d$, "typeVars", $j$) |-> tau'_j,
         #dconsexistsat($T_d$, $n$, $l$) |-> eta_l} thin #kw("in") \
       quad forall k. quad
         #phas_type($cal(D)$, $Delta$, $#lkill($Gamma$, $zeta^?$)$, $Alpha$, $upsilon'_k$,
           tsubst($sigma$, dconsfield($T_d$, $n$, $k$))))$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        avadt($Tau$, $n$, $#kw("cons")$, $(#ov($alpha^?$), theta_0)^?$, $#ov($tau_j$)$, $#ov($upsilon_k$)$,
          $#ov($eta_l$)$, $zeta^?$, $phi$),
        avadt($Tau$, $n$, $#kw("cons")'$, $(#ov($alpha'^?_i$), theta'_0)^?$, $#ov($tau'_j$)$,
          $#ov($upsilon'_k$)$, $#ov($eta_l$)$, $zeta'^?$, $phi'$))$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-Variants],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        = #dfield($T_d$, "typeVars").#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $V.#kw("length") = V'.#kw("length") = #dfield($T_d$, "constructors").#kw("length")
        quad #vlookup($V'$, $n$) = #pnone$,
      $forall m. quad #vlookup($V$, $m$) != #pnone arrow.r.double #vlookup($V'$, $m$) != #pnone$,
      $forall m, #ov($mu_l$), #ov($mu'_l$). quad
        #vlookup($V$, $m$) = #psome($#ov($mu_l$)$) and #vlookup($V'$, $m$) = #psome($#ov($mu'_l$)$)
        arrow.r.double #ov($mu_l$).#kw("length") = #ov($mu'_l$).#kw("length")$,
      $forall m, #ov($mu_l$), #ov($mu'_l$). quad
        #vlookup($V$, $m$) = #psome($#ov($mu_l$)$) and #vlookup($V'$, $m$) = #psome($#ov($mu'_l$)$)
        arrow.r.double forall l. thin #jsubtype($cal(D)$, $#tobc($Delta$)$, $Gamma$, $Alpha$,
          $mu_l$, $mu'_l$)$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> emptyset,
        #dat($T_d$, "typeVars", $j$) |-> tau'_j}$,
      $forall m, #ov($mu'_l$). quad #vlookup($V$, $m$) = #pnone
        and #vlookup($V'$, $m$) = #psome($#ov($mu'_l$)$) arrow.r.double
        #ov($mu'_l$).#kw("length") = #dcons($T_d$, $m$).#kw("fields").#kw("length")$,
      $forall m, #ov($mu'_l$). quad #vlookup($V$, $m$) = #pnone
        and #vlookup($V'$, $m$) = #psome($#ov($mu'_l$)$) arrow.r.double
        forall l. thin #jcompat($cal(D)$, $#tsubst($sigma$, dconsfield($T_d$, $m$, $l$))$, $mu'_l$)$,
      $#ov($upsilon_k$).#kw("length") = #ov($upsilon'_k$).#kw("length")$,
      $forall k. quad #jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$,
        $Lambda union loansOf({upsilon_j | j != k})
          union loansOf({upsilon'_j | j < k})$,
        $upsilon_k$, $upsilon'_k$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avvariants($Tau$, $n$, $#ov($tau_j$)$, $#ov($upsilon_k$)$, $V$)$,
        $#avvariants($Tau$, $n$, $#ov($tau'_j$)$, $#ov($upsilon'_k$)$, $V'$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-Cons-Variants],
      $#dlookup($cal(D)$, $Tau$) = T_d
        quad n < #dfield($T_d$, "constructors").#kw("length")
        quad V.#kw("length") = #dfield($T_d$, "constructors").#kw("length")
        quad forall m. thin #vlookup($V$, $m$) = #pnone$,
      $#ov($upsilon_k$).#kw("length") = #ov($upsilon'_k$).#kw("length")$,
      $forall k. quad #jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$,
        $Lambda union loansOf({upsilon_j | j != k})
          union loansOf({upsilon'_j | j < k})$,
        $upsilon_k$, $upsilon'_k$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        avadt($Tau$, $n$, $#lltrue$, $#pnone$, $#ov($tau$)$, $#ov($upsilon_k$)$, $[]$, $emptyset$,
          $#llfalse$),
        $#avvariants($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon'_k$)$, $V$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-Variants-Cons],
      $#dlookup($cal(D)$, $Tau$) = T_d
        quad n < #dfield($T_d$, "constructors").#kw("length")
        quad V.#kw("length") = #dfield($T_d$, "constructors").#kw("length")$,
      $#ov($upsilon_k$).#kw("length") = #ov($upsilon'_k$).#kw("length")$,
      $forall k. quad #jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$,
        $Lambda union loansOf({upsilon_j | j != k})
          union loansOf({upsilon'_j | j < k})$,
        $upsilon_k$, $upsilon'_k$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avvariants($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_k$)$, $V$)$,
        avadt($Tau$, $n$, $#lltrue$, $#pnone$, $#ov($tau$)$, $#ov($upsilon'_k$)$, $[]$, $emptyset$,
          $#llfalse$))$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-Variants-Adt],
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $#ov($upsilon_k$).#kw("length") = #ov($upsilon'_k$).#kw("length")$,
      $forall k. quad #jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$,
        $Lambda union loansOf({upsilon_j | j != k})
          union loansOf({upsilon'_j | j < k})$,
        $upsilon_k$, $upsilon'_k$)$,
      $#dlookup($cal(D)$, $Tau$) = T_d
        quad #ov($alpha'^?_i$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length")
        quad n < #dfield($T_d$, "constructors").#kw("length")
        quad #dconsexists($T_d$, $n$) = []$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha'^?_i,
         #dat($T_d$, "typeVars", $j$) |-> tau'_j}$,
      $forall k. quad
         #phas_type($cal(D)$, $Delta$, $Gamma$, $Alpha$, $upsilon'_k$,
           tsubst($sigma$, dconsfield($T_d$, $n$, $k$)))$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avvariants($Tau$, $n$, $#ov($tau_j$)$, $#ov($upsilon_k$)$, $V$)$,
        avadt($Tau$, $n$, $#llfalse$,
          $(#psome($(#ov($alpha'^?_i$), #tadt[$Tau$][$#ov($alpha'^?_i$)$][$#ov($tau'_j$)$])$))$,
          $#ov($tau'_j$)$, $#ov($upsilon'_k$)$, $[]$, $emptyset$, $#llfalse$))$,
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
        $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$, $#avite($s$, $b$, $v'$, $tau_(i,0)$, $tau'$)$)$,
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
Subtype-Variants-Cons drops the other variants $V$ of a set of variants: as for
the downcast of Subtype-Adt, the image of the result is below the image of the source.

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
      $cal(D), #tobc($Delta$), Gamma."kill"(beta^?), emptyset tack.r tau_c <= tau_p$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avdmb($beta^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v^?$)$)$,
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
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $alpha^?$, $Alpha$)$, $#kw("true")$, $v_c$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$)$,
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
      $#jforgetv($cal(D)$, $Delta$, $Gamma$,
        $(#kw("if") thin #kw("vis") = #lltrue thin #kw("then") thin Alpha union {beta^?}
          thin #kw("else") thin Alpha)$, $#kw("inside")$, $v$)$,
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
        $#avdsb($beta^?$, $tau_0$, $tau$, $v^?$)$)$,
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
      $cal(D), #tobc($Delta$), Gamma."kill"(alpha^?), emptyset tack.r #tobc($v_c$) <= tau_p
        quad #jforgetv($cal(D)$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $alpha^?$, $Alpha$)$, $#kw("true")$, $v_c$)$,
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
      $cal(D), #tobc($Delta$), Gamma."kill"(alpha^?), emptyset tack.r tau_c <= tau_p$,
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
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Forgettable-FnPtr],
      $$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avfnptr($f$, $#ov($tau$)$, $tau_"fn"$, $tau_("fn",0)$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-MutableBorrow],
      $cal(D), #tobc($Delta$), Gamma."kill"(beta^?), emptyset tack.r #tobc($v_c$) <= tau_p
        quad #jforgetv($cal(D)$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $beta^?$, $Alpha$)$, $#kw("true")$, $v_c$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avmb($ell$, $beta_0$, $beta^?$, $tau_(p,0)$, $tau_p$, $v_c$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-PinnedMutableBorrow],
      $cal(D), #tobc($Delta$), Gamma."kill"(beta^?), emptyset tack.r tau_c <= tau_p$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $beta^?$, $Alpha$)$, $#kw("true")$, $v_c$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avpmb($ell$, $alpha_0$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_c$, $v_c$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-Adt],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $(#kw("cons") arrow.l.r.double (#ov($alpha^?$), theta_0)^? = #pnone)
        quad #dfield($T_d$, "typeVars").#kw("length") = #ov($tau$).#kw("length")$,
      $n < #dfield($T_d$, "constructors").#kw("length") quad
        #ov($upsilon_k$).#kw("length") =
          #dcons($T_d$, $n$).#kw("fields").#kw("length")$,
      $not #kw("cons") and not phi arrow.r.double
        exists #ov($alpha^?$), theta_0. thin (#ov($alpha^?$), theta_0)^? = #psome($(#ov($alpha^?$), theta_0)$) and
        #dfield($T_d$, "lifetimes").#kw("length") = #ov($alpha^?$).#kw("length") and
        #jforgetbc($cal(D)$, $#tobc($Delta$)$, $Gamma$, $Alpha$, $#kw("inside")$,
          $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]$)$,
      $Gamma_h = #lextend($Gamma$, $#ov($eta$)$, ${zeta <= eta | zeta^? = zeta, eta in #ov($eta$)}$)$,
      $forall k. quad #jforgetv($cal(D)$, $Delta$, $Gamma_h$, $Alpha$, $#kw("inside")$, $upsilon_k$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        avadt($Tau$, $n$, $#kw("cons")$, $(#ov($alpha^?$), theta_0)^?$, $#ov($tau$)$, $#ov($upsilon_k$)$,
          $#ov($eta$)$, $zeta^?$, $phi$))$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-Variants],
      $forall k. quad #jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $upsilon_k$)$,
      $#jforgetbc($cal(D)$, $#tobc($Delta$)$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tvariants($Tau$, $#ov($tau$)$, $#vlookup($V$, $m$)$)$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avvariants($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_k$)$, $V$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-IfThenElse],
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $v$)$,
      $#jforgetbc($cal(D)$, $#tobc($Delta$)$, $Gamma$, $Alpha$, $#kw("inside")$, $tau$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$)$,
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
    #psubenvaux($cal(D)$, $Delta$, $#lhext($Gamma$, $Omega$)$, $#loansOf($Omega$)$, $Omega$, $Omega'$)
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
  [$#poverwritable($Omega$, $(#ov($v_i$))$)$], [$::=$],
    [$forall i, #poverwritable($Omega$, $v_i$)$],
  [$#poverwritable($Omega$, $#avbox($v$)$)$], [$::=$],
    [$#kw("true")$],
  [$#poverwritable($Omega$,
    $#avadt($Tau$, $n$, $#kw("cons")$, $(#ov($alpha^?$), theta_0)^?$,
      $#ov($tau$)$, $#ov($upsilon_i$)$, $#ov($eta$)$, $zeta^?$, $phi$)$)$], [$::=$],
    [$forall i, #poverwritable($Omega$, $upsilon_i$)$],
  [$#poverwritable($Omega$,
    $#avvariants($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_i$)$, $V$)$)$], [$::=$],
    [$forall i, #poverwritable($Omega$, $upsilon_i$)$],
  [$#poverwritable($Omega$, $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v$)$)$],
    [$::=$], [$#kw("true")$],
  [$#poverwritable($Omega$, $#avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$)$],
    [$::=$], [$#kw("true")$],
  [$#poverwritable($Omega$, $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v$)$)$],
    [$::=$], [$#kw("true")$],
  [$#poverwritable($Omega$, $#avpmb($ell$, $alpha_0$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_c$, $v$)$)$],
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
  [$#poverwritable($Omega$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#pnone$)$)$],
    [$::=$], [$#kw("true")$],
  [$#poverwritable($Omega$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#psome($v$)$)$)$],
    [$::=$], [$#poverwritable($Omega$, $v$)$],
  [$#poverwritable($Omega$, $#avdsb($alpha^?$, $tau_0$, $tau$, $#pnone$)$)$],
    [$::=$], [$#kw("true")$],
  [$#poverwritable($Omega$, $#avdsb($alpha^?$, $tau_0$, $tau$, $#psome($v$)$)$)$],
    [$::=$], [$#poverwritable($Omega$, $v$)$],
  [$#poverwritable($Omega$, $#avbot($#pnone$, $tau$)$)$], [$::=$], [$#kw("true")$],
  [$#poverwritable($Omega$, $#avfnptr($f$, $#ov($tau$)$, $tau_"fn"$, $tau_("fn",0)$)$)$], [$::=$], [$#kw("true")$],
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
  [$#poverwritable($Omega$, $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$)$],
    [$::=$], [$#poverwritable($Omega$, $v$)$],
)

= Copy

There is no separate #llbca `Copyable` predicate. It was redundant and mixed
BC types with #llbca values. A value is copyable exactly when the `Copy`
judgement below has a result. In particular, `Copy-SharedBorrow` requires a
shared borrow with any optional current lifetime. `Copy-FnPtr` may change the
visible type of the copied function pointer to any function pointer type above
its pinned initial visible type by shared subtyping (the copy keeps the pinned type):
BC may copy a function pointer through a shared borrow, in which case the copy has
the type given by the shared view, which is anchored on the pinned type.
Likewise, `Copy-Adt` may give the copy of an ADT any well-formed header justified
by the copied fields, as BC may copy an ADT through a shared view whose
annotations differ from the value's; for the same reason, `Copy-Adt-Variants` may copy it
as a set of variants, and `Copy-Variants-Skip` copies a set of variants as its actual constructor.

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
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Copy-Adt],
      $forall k. quad #jacopy($cal(D)$, $Delta$, $Gamma$, $upsilon_k$, $upsilon'_k$)$,
      $#dlookup($cal(D)$, $Tau$) = T_d
        quad (#kw("cons")' arrow.l.r.double (#ov($alpha'^?_i$), theta'_0)^? = #pnone)$,
      $#kw("cons") != #kw("cons")' arrow.r.double #dconsexists($T_d$, $n$) = []
        quad phi' = (phi and not #kw("cons")')$,
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $not #kw("cons")' arrow.r.double
       (exists #ov($alpha'^?_i$). thin (#ov($alpha'^?_i$), theta'_0)^? = #psome($(#ov($alpha'^?_i$), #tadt[$Tau$][$#ov($alpha'^?_i$)$][$#ov($tau'_j$)$])$)
       and #ov($alpha'^?_i$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length")
       and n < #dfield($T_d$, "constructors").#kw("length") and \
       quad #jallvalid($Gamma$, $#tadt[$Tau$][$#ov($alpha'^?_i$)$][$#ov($tau'_j$)$]$) and
       #kw("let") thin sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha'^?_i,
         #dat($T_d$, "typeVars", $j$) |-> tau'_j} thin #kw("in") \
       quad forall k. quad
         #phas_type($cal(D)$, $Delta$, $Gamma$, $emptyset$, $upsilon'_k$,
           tsubst($sigma$, dconsfield($T_d$, $n$, $k$))))$,
      $#jacopy($cal(D)$, $Delta$, $Gamma$,
        avadt($Tau$, $n$, $#kw("cons")$, $(#ov($alpha^?$), theta_0)^?$, $#ov($tau_j$)$, $#ov($upsilon_k$)$,
          $[]$, $emptyset$, $phi$),
        avadt($Tau$, $n$, $#kw("cons")'$, $(#ov($alpha'^?_i$), theta'_0)^?$, $#ov($tau'_j$)$, $#ov($upsilon'_k$)$,
          $[]$, $emptyset$, $phi'$))$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Copy-Adt-Variants],
      $forall k. quad #jacopy($cal(D)$, $Delta$, $Gamma$, $upsilon_k$, $upsilon'_k$)$,
      $#dlookup($cal(D)$, $Tau$) = T_d
        quad not #kw("cons") arrow.r.double #dconsexists($T_d$, $n$) = []$,
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $V'.#kw("length") = #dfield($T_d$, "constructors").#kw("length")
        quad #vlookup($V'$, $n$) = #pnone$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> emptyset,
        #dat($T_d$, "typeVars", $j$) |-> tau'_j}$,
      $forall m, #ov($mu_l$). quad #vlookup($V'$, $m$) = #psome($#ov($mu_l$)$) arrow.r.double
        #ov($mu_l$).#kw("length") = #dcons($T_d$, $m$).#kw("fields").#kw("length")$,
      $forall m, #ov($mu_l$). quad #vlookup($V'$, $m$) = #psome($#ov($mu_l$)$) arrow.r.double
        forall l. thin #jcompat($cal(D)$, $#tsubst($sigma$, dconsfield($T_d$, $m$, $l$))$, $mu_l$)$,
      $#jallvalid($Gamma$, $#tvariants($Tau$, $#ov($tau'_j$)$, $#vlookup($V'$, $q$)$)$)$,
      $#jacopy($cal(D)$, $Delta$, $Gamma$,
        avadt($Tau$, $n$, $#kw("cons")$, $(#ov($alpha^?$), theta_0)^?$, $#ov($tau_j$)$, $#ov($upsilon_k$)$,
          $[]$, $emptyset$, $phi$),
        $#avvariants($Tau$, $n$, $#ov($tau'_j$)$, $#ov($upsilon'_k$)$, $V'$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Copy-Variants-Skip],
      $#jacopy($cal(D)$, $Delta$, $Gamma$,
        avadt($Tau$, $n$, $#lltrue$, $#pnone$, $#ov($tau$)$, $#ov($upsilon$)$, $[]$, $emptyset$,
          $#llfalse$), $v'$)$,
      $#jacopy($cal(D)$, $Delta$, $Gamma$,
        $#avvariants($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon$)$, $V$)$, $v'$)$,
    ) $),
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
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Copy-DeadMutableBorrow-Skip],
      $#jacopy($cal(D)$, $Delta$, $Gamma$, $v$, $v'$)$,
      $#jacopy($cal(D)$, $Delta$, $Gamma$,
        $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#psome($v$)$)$, $v'$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Copy-DeadSharedBorrow-Skip],
      $#jacopy($cal(D)$, $Delta$, $Gamma$, $v$, $v'$)$,
      $#jacopy($cal(D)$, $Delta$, $Gamma$,
        $#avdsb($alpha^?$, $tau_0$, $tau$, $#psome($v$)$)$, $v'$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Copy-FnPtr],
      $tau'_"fn" = #tfnptr($n$, $cal(C)'$, $#ov($tau'$)$, $tau'$)
        quad cal(D), #tobc($Delta$), Gamma tack.r tau_("fn",0) ssubtype tau'_"fn"
        quad #jallvalid($Gamma$, $tau'_"fn"$)$,
      $#jacopy($cal(D)$, $Delta$, $Gamma$, $#avfnptr($f$, $#ov($tau$)$, $tau_"fn"$, $tau_("fn",0)$)$, $#avfnptr($f$, $#ov($tau$)$, $tau'_"fn"$, $tau_("fn",0)$)$)$,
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
      $#jacopy($cal(D)$, $Delta$, $Gamma$, $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$, $v'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Copy-IfThenElse],
      $#jacopy($cal(D)$, $Delta$, $Gamma$, $v$, $v'$)
        quad #jcompat($cal(D)$, $tau$, $tau'$)
        quad #jallvalid($Gamma$, $tau'$)$,
      $#jacopy($cal(D)$, $Delta$, $Gamma$,
        $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$, $#avite($s$, $b$, $v'$, $tau'$, $tau'$)$)$,
    ) $),
  ),
  caption: [#llbca copy rules],
)
]

= Moveable

Moveability traverses tuple, ADT and set-of-variants fields, opaque type-variable and fake-loan
payloads, and the payloads retained by bottoms and dead borrows.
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
        avadt($Tau$, $n$, $#kw("cons")$, $(#ov($alpha^?$), theta_0)^?$,
          $#ov($tau$)$, $#ov($upsilon_k$)$, $#ov($eta$)$, $zeta^?$, $phi$))$,
    ) $,
    $ #nrule(
      name: [Moveable-Variants],
      $forall k. quad #pamoveable($cal(D)$, $Delta$, $Omega$, $upsilon_k$)$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$,
        $#avvariants($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_k$)$, $V$)$)$,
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
        $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v^?$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-CyclicMutableBorrow],
      $$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$,
        $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$)$,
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
        $#avdsb($alpha^?$, $tau_0$, $tau$, $v^?$)$)$,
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
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Moveable-CyclicMutableLoan],
      $alpha^? = emptyset$,
      $#jread($Omega$, $pi_l$,
        $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$)
        quad #jwrite($Omega$, $pi_l$, $#avbot($#pnone$, $tau_f$)$, $Omega'$)$,
      $#jread($Omega'$, $pi_b$, $#avcmb($ell$, $Alpha_c$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$)
        quad #pamoveable($cal(D)$, $Delta$, $Omega'$, $v_c$)$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$,
        $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Moveable-PinnedMutableBorrow],
      $$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$,
        $#avpmb($ell$, $alpha_0$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_c$, $v_c$)$)$,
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
      $#pamoveable($cal(D)$, $Delta$, $Omega$, $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-FnPtr],
      $$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$, $#avfnptr($f$, $#ov($tau$)$, $tau_"fn"$, $tau_("fn",0)$)$)$,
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

*Valid variants* (#box[Op-Copy], #box[Reorg-Subtype], and the loop, match and call rules of
@sec-llbca-statements). The rules which create sets of variants (`Copy-Adt-Variants`,
`Subtype-Variants`) are evaluated in the hidden extension $#lhext($Gamma$, $Omega$)$, which would
let the *other* variants of a set mention hidden lifetimes, which BC does not know. The rules which
use the result check, in the restricted context $Gamma$, that the other variants (all but the actual
constructor $n$, whose fields are values) of every set of variants at a visible position have
valid lifetimes:
$
  & #pvariantsvalid($Gamma$, $v$) ::= forall P, Tau, n, #ov($tau$), #ov($upsilon$), V. thin
    P "is visible in" v and #jreadty($v$, $P$, $#avvariants($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon$)$, $V$)$) \
  & quad arrow.r.double #jallvalid($Gamma$, $#tvariantsset($Tau$, $#ov($tau$)$, $V[n |-> #pnone]$)$) \
  & #pvariantsvalid($Gamma$, $Omega$) ::= forall (#ebinding($x$, $v$)) in #ebindings($Omega$). thin
    #pvariantsvalid($Gamma$, $v$) quad (x "named")
$
Positions that are not visible (fields of folded values) are typed in $#lhext($Gamma$, $Omega$)$ and
may legitimately mention hidden lifetimes, so they are not checked.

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
        quad #jacopy($cal(D)$, $Delta$, $#lhext($Gamma$, $Omega$)$, $v$, $v'$)
        quad #pvariantsvalid($Gamma$, $v'$)$,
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
      $#dfield($T_d$, "typeVars").#kw("length") = #ov($tau_j$).#kw("length")$,
      $forall j. #pwellformed($cal(D)$, $#tobc($Delta$)$, $tau_j$)$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> emptyset,
        #dat($T_d$, "typeVars", $j$) |-> tau_j}$,
      $forall k. quad cal(D) tack.r upsilon_k ~
        #tsubst($sigma$, dconsfield($T_d$, $n$, $k$))$,
      $forall k. quad #jeval($cal(D)$, $Delta$, $Gamma$,
        $(\_ |-> upsilon_(k-1), ..., \_ |-> upsilon_1, Omega_(k-1))$,
        $o p_k$, $upsilon_k$,
        $(\_ |-> upsilon_(k-1), ..., \_ |-> upsilon_1, Omega_k)$)$,
      $Omega_m = Omega'$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$,
        $#dcons($Tau$, $n$) chevron.l #ov($tau_j$) chevron.r (o p_1, ..., o p_m)$,
        avadt($Tau$, $n$, $#kw("true")$, $#pnone$, $#ov($tau_j$)$,
          $(upsilon_1, ..., upsilon_m)$, $[]$, $emptyset$, $#llfalse$), $Omega'$)$,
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
Rvalue evaluation may also give back #oabort.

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
      $#jshared_type($cal(D)$, $Delta$, $#lhext($Gamma$, $Omega$)$, $v$, $tau_c$)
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
      $Gamma tack.r beta quad #lhext($Gamma$, $Omega_1$) tack.r alpha_0 >= beta$,
      $#jplaceval($#lhext($Gamma$, $Omega_1$)$, $Omega_1$, $pi_l pconcat [ploan]$, $v_l$,
        $P$, $#kderef($beta$)$, $v$, $pi'$)$,
      $#jshared_type($cal(D)$, $Delta$, $#lhext($Gamma$, $Omega_1$)$, $v$, $tau_c$)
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
      $#jplaceval($#lhext($Gamma$, $Omega_1$)$, $Omega_1$, $pi pconcat [ploan]$, $v_l$, $P$,
        $#kderef($beta$)$, $v$, $pi'$)$,
      $#jshared_type($cal(D)$, $Delta$, $#lhext($Gamma$, $Omega_1$)$, $v$, $tau_c$)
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
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Rv-FnPtr],
      $#dlookup($cal(D)$, $f$) = f_d
        quad #ov($kappa_i$).#kw("length") = #dfield($f_d$, "lifetimes").#kw("length")
        quad #ov($tau_j$).#kw("length") = #dfield($f_d$, "typeVars").#kw("length")$,
      $#pfreshv($n$, $#ov($beta$)$, $#plfts($Gamma$) union #plfts($#ov($kappa_i$)$) union #plfts($#ov($tau_j$)$)$)$,
      $tau_"fn" = #tfnsig($cal(D)$, $f$, $#ov($beta$)$, $#topen($#ov($beta$)$, $#ov($kappa_i$)$)$, $#ov($tau_j$)$)
        = #tfnptr($n$, $cal(C)$, $#ov($tau'_k$)$, $tau'$)$,
      $forall i, thin #jlftlive($#laddlivev($Gamma$, $#ov($beta$)$)$, $#topen($#ov($beta$)$, $kappa_i$)$)
        quad Gamma' = #lextend($Gamma$, $#ov($beta$)$, $#topen($#ov($beta$)$, $cal(C)$)$)$,
      $forall j, thin #jalllive($Gamma$, $tau_j$)
        quad forall j, thin #pwellformed($cal(D)$, $#tobc($Delta$)$, $tau_j$)$,
      $forall j, thin #dat($f_d$, "move", $j$) arrow.r.double
        #pmoveable($cal(D)$, $Delta$, $tau_j$)
        quad forall j, thin #dat($f_d$, "copy", $j$) arrow.r.double
        #pcopyable($cal(D)$, $Delta$, $tau_j$)$,
      $forall j, thin #dat($f_d$, "forget", $j$) arrow.r.double
        #jforgetbc($cal(D)$, $Delta$, $Gamma'$, $emptyset$, $#kw("false")$, $tau_j$)$,
      $forall j, thin #symbof($tau_j$) = emptyset$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $#efnptr($f$, $n$, $#ov($kappa_i$)$, $#ov($tau_j$)$)$,
        $#avfnptr($f$, $#ov($tau_j$)$, $tau_"fn"$, $tau_"fn"$)$, $Omega$)$,
    ) $),
    $ #nrule(
      name: [Rv-BoolNot],
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p$, $v$, $Omega'$)
        quad #tobc($v$) = sans("bool")$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $!o p$, $#vboolneg($v$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-BinOp-Arith],
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p_1$, $v_1$, $Omega_1$)
        quad #tobc($v_1$) = tau_"int"$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega_1$, $o p_2$, $v_2$, $Omega_2$)
        quad #tobc($v_2$) = tau_"int"$,
      $not #varithabort($dot.o_"arith"$, $v_1$, $v_2$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p_1 dot.o_"arith" o p_2$,
        $#varith($dot.o_"arith"$, $v_1$, $v_2$)$, $Omega_2$)$,
    ) $,
    $ #nrule(
      name: [Rv-BinOp-Abort],
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p_1$, $v_1$, $Omega_1$)
        quad #tobc($v_1$) = tau_"int"$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega_1$, $o p_2$, $v_2$, $Omega_2$)
        quad #tobc($v_2$) = tau_"int"$,
      $#varithabort($dot.o_"arith"$, $v_1$, $v_2$)$,
      $#jevalabort($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p_1 dot.o_"arith" o p_2$)$,
    ) $,
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Rv-BinOp-Cmp],
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p_1$, $v_1$, $Omega_1$)
        quad #tobc($v_1$) = tau_"int"$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega_1$, $o p_2$, $v_2$, $Omega_2$)
        quad #tobc($v_2$) = tau_"int"$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p_1 dot.o_"cmp" o p_2$,
        $#vcmp($dot.o_"cmp"$, $v_1$, $v_2$)$, $Omega_2$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Rv-BinOp-BoolCmp],
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p_1$, $v_1$, $Omega_1$)
        quad #tobc($v_1$) = sans("bool")$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega_1$, $o p_2$, $v_2$, $Omega_2$)
        quad #tobc($v_2$) = sans("bool")$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p_1 dot.o_"cmp" o p_2$,
        $#vcmp($dot.o_"cmp"$, $v_1$, $v_2$)$, $Omega_2$)$,
    ) $),
    $ #nrule(
      name: [Rv-IntNot],
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p$, $v$, $Omega'$)
        quad #tobc($v$) = tau_"int"$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $!o p$, $#vintnot($v$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-IntNeg],
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p$, $v$, $Omega'$)
        quad #tobc($v$) = tau_"int" quad #psigned($tau_"int"$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $-o p$, $#vneg($v$)$, $Omega'$)$,
    ) $,
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Rv-BinOp-Bit],
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p_1$, $v_1$, $Omega_1$)
        quad #tobc($v_1$) = tau_"int"$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega_1$, $o p_2$, $v_2$, $Omega_2$)
        quad #tobc($v_2$) = tau_"int"$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p_1 dot.o_"bit" o p_2$,
        $#vbit($dot.o_"bit"$, $v_1$, $v_2$)$, $Omega_2$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Rv-BinOp-BoolBit],
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p_1$, $v_1$, $Omega_1$)
        quad #tobc($v_1$) = sans("bool")$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega_1$, $o p_2$, $v_2$, $Omega_2$)
        quad #tobc($v_2$) = sans("bool")$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p_1 dot.o_"bit" o p_2$,
        $#vbit($dot.o_"bit"$, $v_1$, $v_2$)$, $Omega_2$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Rv-BinOp-Shift],
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p_1$, $v_1$, $Omega_1$)
        quad #tobc($v_1$) = tau_"int"$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega_1$, $o p_2$, $v_2$, $Omega_2$)
        quad #tobc($v_2$) = tau'_"int"$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p_1 dot.o_"shift" o p_2$,
        $#vshift($dot.o_"shift"$, $v_1$, $v_2$)$, $Omega_2$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Rv-IntCast],
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p$, $v$, $Omega'$)
        quad #tobc($v$) = tau'_"int"$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $#ecast($o p$, $tau_"int"$)$,
        $#vcast($tau_"int"$, $v$)$, $Omega'$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Rv-BoolCast],
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p$, $v$, $Omega'$)
        quad #tobc($v$) = sans("bool")$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $#ecast($o p$, $tau_"int"$)$,
        $#vcast($tau_"int"$, $v$)$, $Omega'$)$,
    ) $),
    $ #nrule(
      name: [Rv-New],
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p$, $v$, $Omega'$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $#enew($o p$)$,
        $#avbox($v$)$, $Omega'$)$,
    ) $,
  ),
  caption: [#llbca rvalue evaluation rules],
)
]

We define operations over literals in a straightforward manner:
$
  & #vboolneg($#avliteral($#llfalse$, $l i t$, symbol: $(s, #kw("vis"))^?$)$)
    ::= #avliteral($#llfalse$, $(#vboolneg($l i t$))$) \
  & #varith($dot.o_"arith"$,
      $#avliteral($#llfalse$, $l i t_0$, symbol: $(s_0, #kw("vis")_0)^?$)$,
      $#avliteral($#llfalse$, $l i t_1$, symbol: $(s_1, #kw("vis")_1)^?$)$) \
  & quad ::= #avliteral($#llfalse$, $(#varith($dot.o_"arith"$, $l i t_0$, $l i t_1$))$) \
  & #varithabort($dot.o_"arith"$,
      $#avliteral($#llfalse$, $l i t_0$, symbol: $(s_0, #kw("vis")_0)^?$)$,
      $#avliteral($#llfalse$, $l i t_1$, symbol: $(s_1, #kw("vis")_1)^?$)$) \
  & quad ::= #varithabort($dot.o_"arith"$, $l i t_0$, $l i t_1$) \
  & #vcmp($dot.o_"cmp"$,
      $#avliteral($#llfalse$, $l i t_0$, symbol: $(s_0, #kw("vis")_0)^?$)$,
      $#avliteral($#llfalse$, $l i t_1$, symbol: $(s_1, #kw("vis")_1)^?$)$) \
  & quad ::= #avliteral($#llfalse$, $(#vcmp($dot.o_"cmp"$, $l i t_0$, $l i t_1$))$) \
  & #vbit($dot.o_"bit"$,
      $#avliteral($#llfalse$, $l i t_0$, symbol: $(s_0, #kw("vis")_0)^?$)$,
      $#avliteral($#llfalse$, $l i t_1$, symbol: $(s_1, #kw("vis")_1)^?$)$) \
  & quad ::= #avliteral($#llfalse$, $(#vbit($dot.o_"bit"$, $l i t_0$, $l i t_1$))$) \
  & #vshift($dot.o_"shift"$,
      $#avliteral($#llfalse$, $l i t_0$, symbol: $(s_0, #kw("vis")_0)^?$)$,
      $#avliteral($#llfalse$, $l i t_1$, symbol: $(s_1, #kw("vis")_1)^?$)$) \
  & quad ::= #avliteral($#llfalse$, $(#vshift($dot.o_"shift"$, $l i t_0$, $l i t_1$))$) \
  & #vintnot($#avliteral($#llfalse$, $l i t$, symbol: $(s, #kw("vis"))^?$)$)
    ::= #avliteral($#llfalse$, $(#vintnot($l i t$))$) \
  & #vneg($#avliteral($#llfalse$, $l i t$, symbol: $(s, #kw("vis"))^?$)$)
    ::= #avliteral($#llfalse$, $(#vneg($l i t$))$) \
  & #vcast($tau_"int"$, $#avliteral($#llfalse$, $l i t$, symbol: $(s, #kw("vis"))^?$)$)
    ::= #avliteral($#llfalse$, $(#vcast($tau_"int"$, $l i t$))$),
$
where #raw("arith"), #raw("arith_abort"), #raw("cmp"), #raw("bit"), #raw("shift"),
#raw("not"), #raw("neg") and #raw("cast") on literals are defined as in PL.

= Reorganizations <sec-llbca-reorganizations>

The predicate $#pnolft($Gamma$, $tau$)$ checks that every inspected lifetime
in $tau$ is empty or live in the supplied target context $Gamma$. It recurses
through BC types except bottom annotations and the layout arguments of unfolded constructors and
sets of variants:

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
    &quad and #pnolft($Gamma$, $tau_p$) \
    &quad and #pnolft($Gamma$, $tau_f$) \
  #pnolft($Gamma$, $#tmutl($alpha^?$, $tau$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) \
    &quad and #pnolft($Gamma$, $tau$) \
  #pnolft($Gamma$, $#tshrl($alpha^?$, $tau$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) \
    &quad and #pnolft($Gamma$, $tau$) \
  #pnolft($Gamma$,
      $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) and #plftvalid($Gamma$, $beta^?$) \
    &quad and #pnolft($Gamma$, $tau_p$) \
    &quad and #pnolft($Gamma$, $tau_c$) \
    &quad and #pnolft($Gamma$, $tau_f$) \
  #pnolft($Gamma$, $#tadt[$Tau$][$#ov($alpha^?_i$)$][$#ov($tau_j$)$]$)
    &::= forall i. thin #plftvalid($Gamma$, $alpha^?_i$) \
    &quad and forall j. #pnolft($Gamma$, $tau_j$) \
  #pnolft($Gamma$, $#tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_k$)$)$)
    &::= forall k. #pnolft($Gamma$, $upsilon_k$) \
  #pnolft($Gamma$, $#tbot($tau$)$) &::= top \
  #pnolft($Gamma$, $#tsymb($s$, $tau_"lit"$)$) &::= top \
  #pnolft($Gamma$, $#tite($s$, $tau_0$, $tau_1$)$)
    &::= #pnolft($Gamma$, $tau_0$) and #pnolft($Gamma$, $tau_1$) \
  #pnolft($Gamma$, $#tvariants($Tau$, $#ov($tau$)$, $#vlookup($V$, $n$)$)$)
    &::= forall n, #ov($upsilon_k$). thin #vlookup($V$, $n$) = #psome($#ov($upsilon_k$)$)
      arrow.r.double forall k. #pnolft($Gamma$, $upsilon_k$)
$
$
  & #pnolft($Gamma$, $#tfnptr($n$, $cal(C)$, $#ov($tau_k$)$, $tau$)$) ::= exists #ov($beta$). \
  & quad #pfreshv($n$, $#ov($beta$)$,
        $#plfts($Gamma$) union #plfts($#tfnptr($n$, $cal(C)$, $#ov($tau_k$)$, $tau$)$)$) \
  & quad and #jallvalid($#laddlivev($Gamma$, $#ov($beta$)$)$, $#topen($#ov($beta$)$, $cal(C)$)$) \
  & quad and (forall k. #pnolft($#laddlivev($Gamma$, $#ov($beta$)$)$, $#topen($#ov($beta$)$, $tau_k$)$)) \
  & quad and #pnolft($#laddlivev($Gamma$, $#ov($beta$)$)$, $#topen($#ov($beta$)$, $tau$)$).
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
      $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#pnone$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) \
  #pnolft($Gamma$,
      $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#psome($v$)$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) \
    &quad and #pnolft($Gamma$, $v$) \
  #pnolft($Gamma$, $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) \
  #pnolft($Gamma$, $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) \
    &quad and #pnolft($Gamma$, $v_c$) \
  #pnolft($Gamma$, $#avpmb($ell$, $alpha_0$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_c$, $v_c$)$)
    &::= #jlftlive($Gamma$, $alpha_0$) \
    &quad and #plftvalid($Gamma$, $beta^?$) \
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
  #pnolft($Gamma$, $#avdsb($alpha^?$, $tau_0$, $tau$, $#pnone$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) \
  #pnolft($Gamma$, $#avdsb($alpha^?$, $tau_0$, $tau$, $#psome($v$)$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) \
    &quad and #pnolft($Gamma$, $v$) \
  #pnolft($Gamma$, $#avbox($v$)$) &::= #pnolft($Gamma$, $v$) \
  #pnolft($Gamma$, avadt($Tau$, $n$, $#kw("cons")$, $(#ov($alpha^?$), theta_0)^?$, $#ov($tau$)$, $#ov($upsilon_k$)$,
      $#ov($eta$)$, $zeta^?$, $phi$))
    &::= forall k. #pnolft($Gamma$, $upsilon_k$) \
  #pnolft($Gamma$, $#avvariants($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_k$)$, $V$)$)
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
  #pnolft($Gamma$, $#avfnptr($f$, $#ov($tau$)$, $tau_"fn"$, $tau_("fn",0)$)$)
    &::= top \
  #pnolft($Gamma$, $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$)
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
inside #llbca values. We do the same for the lifetimes of the type arguments of
a function pointer (`EndValue-FnPtr`).
]

For environments:
$
  #pnolft($Gamma$, $Omega$)
  &::= forall b v,
    ((b, v) in Omega."bindings") arrow.r.double
    #pnolft($#lhext($Gamma$, $Omega$)$, $v$).
$

We lift the BC lifetime-ending judgement from `doc/BC/12-reorganization.typ` to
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
        quad forall i. #jend($cal(D)$, $Gamma$, $tau_f^i$, $tau'^i_f$)$,
      $#jend($cal(D)$, $Gamma$,
        $#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $(#ov($tau_f^i$))$)$,
        $#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau'_f$, $(#ov($tau'^i_f$))$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-CyclicMutLoan],
      $Alpha'_c = #plftvalidset($Gamma$, $Alpha_c$)$,
      $#jend($cal(D)$, $Gamma$, $tau_f$, $tau'_f$)
        quad forall i. #jend($cal(D)$, $Gamma$, $tau_f^i$, $tau'^i_f$)$,
      $#jend($cal(D)$, $Gamma$,
        $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $(#ov($tau_f^i$))$)$,
        $#avcml($#kw("vis")$, $ell$, $Alpha'_c$, $alpha^?$, $tau'_f$, $(#ov($tau'^i_f$))$)$)$,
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
      $#jend($cal(D)$, $Gamma$, $tau_0$, $tau'_0$)
        quad #jend($cal(D)$, $Gamma$, $tau$, $tau'$)$,
      $#jend($cal(D)$, $Gamma$,
        $#avdsb($alpha^?$, $tau_0$, $tau$, $#pnone$)$,
        $#avdsb($alpha^?$, $tau'_0$, $tau'$, $#pnone$)$)$,
    ) $,
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [EndValue-DeadSharedBorrow-Some],
      $#jend($cal(D)$, $Gamma$, $tau_0$, $tau'_0$)
        quad #jend($cal(D)$, $Gamma$, $tau$, $tau'$)
        quad #jend($cal(D)$, $Gamma$, $v$, $v'$)$,
      $#jend($cal(D)$, $Gamma$,
        $#avdsb($alpha^?$, $tau_0$, $tau$, $#psome($v$)$)$,
        $#avdsb($alpha^?$, $tau'_0$, $tau'$, $#psome($v'$)$)$)$,
    ) $),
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
      $#jend($cal(D)$, $Gamma$, $tau_(p,0)$, $tau'_(p,0)$)
        quad #jend($cal(D)$, $Gamma$, $tau_p$, $tau'_p$)$,
      $#jend($cal(D)$, $Gamma$, $tau_(c,0)$, $tau'_(c,0)$)
        quad #jend($cal(D)$, $Gamma$, $tau_c$, $tau'_c$)$,
      $#jend($cal(D)$, $Gamma$,
        $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#pnone$)$,
        $#avdmb($alpha^?$, $tau'_(p,0)$, $tau'_p$, $tau'_(c,0)$, $tau'_c$, $#pnone$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [EndValue-DeadMutBorrow-Some],
      $#jend($cal(D)$, $Gamma$, $tau_(p,0)$, $tau'_(p,0)$)
        quad #jend($cal(D)$, $Gamma$, $tau_p$, $tau'_p$)$,
      $#jend($cal(D)$, $Gamma$, $tau_(c,0)$, $tau'_(c,0)$)
        quad #jend($cal(D)$, $Gamma$, $tau_c$, $tau'_c$)
        quad #jend($cal(D)$, $Gamma$, $v$, $v'$)$,
      $#jend($cal(D)$, $Gamma$,
        $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#psome($v$)$)$,
        $#avdmb($alpha^?$, $tau'_(p,0)$, $tau'_p$, $tau'_(c,0)$, $tau'_c$, $#psome($v'$)$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [EndValue-CyclicMutBorrow],
      $Alpha'_c = #plftvalidset($Gamma$, $Alpha_c$)$,
      $#jend($cal(D)$, $Gamma$, $tau_(p,0)$, $tau'_(p,0)$)
        quad #jend($cal(D)$, $Gamma$, $tau_p$, $tau'_p$)$,
      $#jend($cal(D)$, $Gamma$, $tau_(c,0)$, $tau'_(c,0)$)
        quad #jend($cal(D)$, $Gamma$, $tau_c$, $tau'_c$)$,
      $#jend($cal(D)$, $Gamma$, $v_c$, $v'_c$)$,
      $#jend($cal(D)$, $Gamma$,
        $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$,
        $#avcmb($ell$, $Alpha'_c$, $alpha^?$, $tau'_(p,0)$, $tau'_p$, $tau'_(c,0)$, $tau'_c$, $v'_c$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [EndValue-PinnedMutBorrow],
      $#jend($cal(D)$, $Gamma$, $tau_(p,0)$, $tau'_(p,0)$)
        quad #jend($cal(D)$, $Gamma$, $tau_p$, $tau'_p$)$,
      $#jend($cal(D)$, $Gamma$, $tau_c$, $tau'_c$)
        quad #jend($cal(D)$, $Gamma$, $v_c$, $v'_c$)$,
      $#jend($cal(D)$, $Gamma$,
        $#avpmb($ell$, $alpha_0$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_c$, $v_c$)$,
        $#avpmb($ell$, $alpha_0$, $beta^?$, $tau'_(p,0)$, $tau'_p$, $tau'_c$, $v'_c$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [EndValue-VirtualMutLoan],
      $#jend($cal(D)$, $Gamma$, $v$, $v'$)$,
      $#jend($cal(D)$, $Gamma$, $tau_f$, $tau'_f$)$,
      $forall i. #jend($cal(D)$, $Gamma$, $tau_f^i$, $tau'^i_f$)$,
      $#jend($cal(D)$, $Gamma$,
        $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $(#ov($tau_f^i$))$)$,
        $#avvml($alpha_0$, $alpha$, $v'$, $tau'_f$, $(#ov($tau'^i_f$))$)$)$,
    ) $),


    grid.cell(colspan: 2,
    $ #nrule(
      name: [EndValue-Adt],
      $forall i. quad alpha'^?_i = #pendc($Gamma$, $alpha^?_i$)$,
      $forall j. quad #jend($cal(D)$, $Gamma$, $tau_j$, $rho_j$)
        quad #jend($cal(D)$, $Gamma$, $theta_0$, $theta'_0$)$,
      $forall k. quad #jend($cal(D)$, $Gamma$, $upsilon_k$, $upsilon'_k$)
        quad zeta'^? = #pendc($Gamma$, $zeta^?$)$,
      $#jend($cal(D)$, $Gamma$, avadt($Tau$, $n$, $#llfalse$, $(#psome($(#ov($alpha^?_i$), theta_0)$))$, $#ov($tau_j$)$, $#ov($upsilon_k$)$,
          $#ov($eta$)$, $zeta^?$, $phi$),
        avadt($Tau$, $n$, $#llfalse$, $(#psome($(#ov($alpha'^?_i$), theta'_0)$))$, $#ov($rho_j$)$,
          $#ov($upsilon'_k$)$, $#ov($eta$)$, $zeta'^?$, $phi$))$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [EndValue-Cons],
      $#ov($tau_j$).#kw("length") = #ov($rho_j$).#kw("length")$,
      $forall j. quad #jcompat($cal(D)$, $tau_j$, $rho_j$)$,
      $forall k. quad #jend($cal(D)$, $Gamma$, $upsilon_k$, $upsilon'_k$)$,
      $#jend($cal(D)$, $Gamma$,
        avadt($Tau$, $n$, $#lltrue$, $#pnone$, $#ov($tau_j$)$, $#ov($upsilon_k$)$, $[]$, $emptyset$, $#llfalse$),
        avadt($Tau$, $n$, $#lltrue$, $#pnone$, $#ov($rho_j$)$, $#ov($upsilon'_k$)$, $[]$, $emptyset$, $#llfalse$))$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [EndValue-Variants],
      $forall k. quad #jend($cal(D)$, $Gamma$, $upsilon_k$, $upsilon'_k$)$,
      $#jend($cal(D)$, $Gamma$, $#tvariants($Tau$, $#ov($tau_j$)$, $#vlookup($V$, $m$)$)$,
        $#tvariants($Tau$, $#ov($rho_j$)$, $#vlookup($V'$, $m$)$)$)$,
      $#jend($cal(D)$, $Gamma$,
        $#avvariants($Tau$, $n$, $#ov($tau_j$)$, $#ov($upsilon_k$)$, $V$)$,
        $#avvariants($Tau$, $n$, $#ov($rho_j$)$, $#ov($upsilon'_k$)$, $V'$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [EndValue-FnPtr],
      $forall j. quad tau'_j = #tsubst(${beta |-> emptyset | Gamma tack.r #ldead($beta$)}$, $tau_j$)$,
      $#jend($cal(D)$, $Gamma$, $tau_"fn"$, $tau'_"fn"$)
        quad #jend($cal(D)$, $Gamma$, $tau_("fn",0)$, $tau'_("fn",0)$)$,
      $#jend($cal(D)$, $Gamma$, $#avfnptr($f$, $#ov($tau_j$)$, $tau_"fn"$, $tau_("fn",0)$)$,
        $#avfnptr($f$, $#ov($tau'_j$)$, $tau'_"fn"$, $tau'_("fn",0)$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [EndValue-IfThenElse],
      $#jend($cal(D)$, $Gamma$, $v$, $v'$)
        quad #jend($cal(D)$, $Gamma$, $tau_(i,0)$, $tau'_(i,0)$)
        quad #jend($cal(D)$, $Gamma$, $tau$, $tau'$)$,
      $#jend($cal(D)$, $Gamma$,
        $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$, $#avite($s$, $b$, $v'$, $tau'_(i,0)$, $tau'$)$)$,
    ) $),),
  caption: [#llbca lifetime-ending rules],
)]

In #box[EndValue-FnPtr], the substitution
$#tsubst(${beta |-> emptyset | Gamma tack.r #ldead($beta$)}$, $tau_j$)$ replaces the
dead lifetimes of the type arguments with $emptyset$; it is not applied inside the
layout annotations (bottom types, type arguments of constructor applications), which
may thus keep dead lifetimes: this is harmless as they only carry layout information.

As in BC, the BC type carried by a bottom is only a memory-layout witness, so
the #box[EndValue-Bottom] rules may replace it by any compatible type rather
than preserving it, exactly as BC's #box[End-Bottom] does.
#box[EndValue-Cons] likewise permits compatible replacements of the constructor's
layout arguments and ends only its actual fields; #box[EndValue-Variants] ends the BC types of the
other variants with BC's #box[End-Variants]. Because
$#pnolft($Gamma$, $v$)$ holds before the lifetime-ending judgement is applied,
the judgement does not remove any remaining value-level loan or borrow
constructor. We lift it pointwise to environments using the same notation;
every value premise uses the hidden extension of the supplied target,
$#lhext($Gamma$, $Omega$)$.

*Definition ($#box[#raw("inst_forgettable")]$):* a BC type is an *instantiated
forgettable* type if it instantiates a type that is forgettable in a type declaration, or in the
context of one of its constructors (for the field types of a folded value),
at lifetime arguments that are not dead and with endable forget-selected arguments.
The context may be extended by fresh lifetimes $#ov($g_m$)$, each below the live lifetimes
before it, instantiated by lifetimes $#ov($delta_m$)$ that are not dead (the existential lifetimes
of nested folded values):
$
  #pinstforgettable($cal(D)$, $Delta$, $Gamma$, $tau$) ::= \
  & exists Tau, T_d, tau_d, Alpha_d, #kw("inside"), #ov($alpha^?_i$), #ov($tau_j$),
    #ov($g_m$), #ov($delta_m$). thin
    #dlookup($cal(D)$, $Tau$) = T_d \
  & quad and #dfield($T_d$, "lifetimes").#kw("length") = #ov($alpha^?_i$).#kw("length")
    and #dfield($T_d$, "typeVars").#kw("length") = #ov($tau_j$).#kw("length") \
  & quad and #ov($g_m$).#kw("length") = #ov($delta_m$).#kw("length") \
  & quad and #ov($g_m$) "pairwise distinct" and (forall m. thin g_m in.not #dfield($T_d$, "lifetimes")) \
  & quad and #jforgetbc($cal(D)$, $#dtyvarctx($T_d$)$, $#lfreshbelows($Gamma_d$, $g$)$,
    $Alpha_d$, $#kw("inside")$, $tau_d$) \
  & quad quad "with" Gamma_d = #dfield($T_d$, "lifetimes") union #dfield($T_d$, "lifetimeConstraints") \
  & quad and (forall i. thin not (Gamma tack.r #ldead($alpha^?_i$)))
    and (forall m. thin not (Gamma tack.r #ldead($delta_m$))) \
  & quad and (forall j. thin #dat($T_d$, "forget", $j$) arrow.r.double
      #pendable($cal(D)$, $#tobc($Delta$)$, $Gamma$, $tau_j$)) \
  & quad and tau = tsubst(sigma, tau_d) "with" sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha^?_i,
    #dat($T_d$, "typeVars", $j$) |-> tau_j, g_m |-> delta_m} \
  & or exists Tau, T_d, n, tau_d, Alpha_d, #kw("inside"), #ov($alpha^?_i$), #ov($tau_j$),
    #ov($gamma_l$), #ov($g_m$), #ov($delta_m$). thin
    #dlookup($cal(D)$, $Tau$) = T_d \
  & quad and #dfield($T_d$, "lifetimes").#kw("length") = #ov($alpha^?_i$).#kw("length")
    and #dfield($T_d$, "typeVars").#kw("length") = #ov($tau_j$).#kw("length") \
  & quad and #dconsexists($T_d$, $n$).#kw("length") = #ov($gamma_l$).#kw("length")
    and #ov($g_m$).#kw("length") = #ov($delta_m$).#kw("length") \
  & quad and #ov($g_m$) "pairwise distinct"
    and (forall m. thin g_m in.not #dfield($T_d$, "lifetimes") union #dconsexists($T_d$, $n$)) \
  & quad and #jforgetbc($cal(D)$, $#dtyvarctx($T_d$)$, $#lfreshbelows($Gamma_n$, $g$)$,
    $Alpha_d$, $#kw("inside")$, $tau_d$) \
  & quad quad "with" Gamma_n = #dfield($T_d$, "lifetimes") union #dconsexists($T_d$, $n$)
    union #dfield($T_d$, "lifetimeConstraints") \
  & quad and (forall i. thin not (Gamma tack.r #ldead($alpha^?_i$)))
    and (forall l. thin not (Gamma tack.r #ldead($gamma_l$))) \
  & quad and (forall m. thin not (Gamma tack.r #ldead($delta_m$))) \
  & quad and (forall j. thin #dat($T_d$, "forget", $j$) arrow.r.double
      #pendable($cal(D)$, $#tobc($Delta$)$, $Gamma$, $tau_j$)) \
  & quad and tau = tsubst(sigma, tau_d) "with" sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha^?_i,
    #dat($T_d$, "typeVars", $j$) |-> tau_j, \
  & quad quad #dconsexistsat($T_d$, $n$, $l$) |-> gamma_l, g_m |-> delta_m}
$

*Definition ($#box[#raw("endable_source")]$):* a BC type, located where the
enclosing shared loans are $Alpha$, is an *endable source* if it has an endable,
forgettable or instantiated forgettable supertype (forgettable at
$#kw("inside") = #kw("true")$, as in the premise of
`Subtype-MutableLoan-RightForget`):
$
  #pendablesource($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau$) ::= &
    (exists tau'. thin #jsubtype($cal(D)$, $#tobc($Delta$)$, $Gamma$, $Alpha$, $tau$, $tau'$)
    and (#pendable($cal(D)$, $#tobc($Delta$)$, $Gamma$, $tau'$) \
  & quad quad or #jforgetbc($cal(D)$, $#tobc($Delta$)$, $Gamma$, $Alpha$, $#kw("true")$, $tau'$))) \
  & quad or (exists Alpha', tau'. thin #jsubtype($cal(D)$, $#tobc($Delta$)$, $Gamma$, $Alpha'$, $tau$, $tau'$)
    and #pinstforgettable($cal(D)$, $Delta$, $Gamma$, $tau'$))
$

*Definition ($#box[#raw("endable_dying")]$):* every borrow that dies can give
back. Whether a borrow dies is decided by its concrete lifetimes only ($alpha_0$,
$beta_0$); the definition is used with $Gamma$ the killed context. As in the
local well-formedness, $Alpha$ is the set of enclosing shared loans. BC types are never entered.
#[
  #show math.equation: set block(breakable: true)
$
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avlit($(s, #kw("vis"))^?$, $v_"lit"$)$)
    ::= #kw("true") \
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avvar($a$, $v$)$)
    ::= #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v$) \
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $(#ov($v_i$))$)
    ::= forall i, thin #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v_i$) \
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v_c$)$) \
  & quad ::= ((Gamma tack.r #ldead($alpha_0$)) arrow.r.double
      #jsubtype($cal(D)$, $#tobc($Delta$)$, $Gamma$, $emptyset$, $#tobc($v_c$)$, $tau_p$)) \
  & quad quad and #pendabledying($cal(D)$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $alpha_0$, $Alpha$)$, $v_c$) \
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#pnone$)$)
    ::= #kw("true") \
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#psome($v$)$)$)
    ::= #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v$) \
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$) \
  & quad ::= #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha_c$, $v_c$) \
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avpmb($ell$, $alpha_0$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_c$, $v_c$)$) \
  & quad ::= #pendabledying($cal(D)$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $alpha_0$, $Alpha$)$, $v_c$) \
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$) \
  & quad ::= (Gamma tack.r #ldead($alpha_0$)) arrow.r.double
      #pendablesource($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#platest($tau_f$, $tau_s$)$) \
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$)
    ::= #kw("true") \
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$)
    ::= #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v$) \
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avfml($alpha^?$, $v$)$)
    ::= #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v$) \
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$)$) \
  & quad ::= #pendabledying($cal(D)$, $Delta$, $Gamma$,
      $(#kw("if") #kw("vis") #kw("then") Alpha union {alpha^?} #kw("else") Alpha)$, $v$) \
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$)
    ::= #kw("true") \
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avdsb($alpha^?$, $tau_0$, $tau$, $#pnone$)$)
    ::= #kw("true") \
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avdsb($alpha^?$, $tau_0$, $tau$, $#psome($v$)$)$)
    ::= #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v$) \
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$,
      $#avrb($#kw("res")$, $ell$, $alpha_0$, $alpha$, $tau_p$, $tau_s$,
        $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$)$) \
  & quad ::= ((Gamma tack.r #ldead($alpha_0$)) arrow.r.double
      #pendablesource($cal(D)$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $beta_0$, $Alpha$)$,
        $#platest($tau_p$, $tau_s$)$)) \
  & quad quad and ((Gamma tack.r #ldead($beta_0$)) arrow.r.double
      #jsubtype($cal(D)$, $#tobc($Delta$)$, $Gamma$, $emptyset$,
        $#platest($tau_p$, $tau_s$)$, $tau_f$)) \
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)$)
    ::= #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v_b$) \
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$)$) \
  & quad ::= (Gamma tack.r #ldead($beta_0$)) arrow.r.double
      (#jsubtype($cal(D)$, $#tobc($Delta$)$, $Gamma$, $emptyset$,
        $#platest($tau_p$, $tau_s$)$, $tau_f$) \
  & quad quad and #pendablesource($cal(D)$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $beta_0$, $Alpha$)$,
        $#platest($tau_p$, $tau_s$)$)) \
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$,
      $#avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
        $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$) \
  & quad ::= ((#kw("res") and Gamma tack.r #ldead($alpha_0$)) arrow.r.double
      (#jsubtype($cal(D)$, $#tobc($Delta$)$, $Gamma$, $emptyset$, $#tobc($v_c$)$, $tau_p$) \
  & quad quad quad and #jforgetv($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("true")$, $v_c$))) \
  & quad quad and ((Gamma tack.r #ldead($beta_0$)) arrow.r.double
      #pendablesource($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#platest($tau_f$, $tau_s$)$)) \
  & quad quad and #pendabledying($cal(D)$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $alpha_0$, $Alpha$)$, $v_c$) \
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$)$)
    ::= #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v_l$) \
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$,
      $#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$) \
  & quad ::= ((Gamma tack.r #ldead($beta_0$)) arrow.r.double
      #pendablesource($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#platest($tau_f$, $tau_s$)$)) \
  & quad quad and #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha_c$, $v_c$) \
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avbox($v$)$)
    ::= #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v$) \
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avbot($#pnone$, $tau$)$)
    ::= #kw("true") \
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avbot($#psome($v$)$, $tau$)$)
    ::= #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v$) \
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avfnptr($f$, $#ov($tau$)$, $tau_"fn"$, $tau_("fn",0)$)$)
    ::= #kw("true") \
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avadt($Tau$, $n$, $#kw("cons")$, $(#ov($alpha^?$), theta_0)^?$, $#ov($tau$)$, $#ov($upsilon_k$)$,
      $#ov($eta$)$, $zeta^?$, $phi$)$) \
  & quad ::= forall k, thin #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $upsilon_k$) \
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avvariants($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_k$)$, $V$)$) \
  & quad ::= forall k, thin #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $upsilon_k$) \
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$)
    ::= #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v$)
$
]

For environments, *all* the bindings are checked, named and anonymous, in every frame:

#grid(
  columns: (auto, auto, 1fr),
  column-gutter: 0.5em,
  [#pendabledyingenv($cal(D)$, $Delta$, $Gamma$, $Omega$)], [$::=$],
  [$forall (#ebinding($b$, $v$)) in #ebindings($Omega$),
    thin #pendabledying($cal(D)$, $Delta$, $#lhext($Gamma$, $Omega$)$, $emptyset$, $v$)$],
)

#info[
  `Reorg-EndLifetimes` only requires the borrows that die to be able to give
  back. #llbca values carry concrete lifetimes ($alpha_0$, $beta_0$) that never
  change, so a borrow whose BC lifetime was forgotten ($emptyset$) still dies
  exactly when its concrete lifetime dies, and is still checked; BC only sees
  the views, and must conservatively require the whole environment to be
  endable. This matters because `Reorg-Subtype` can make the whole environment
  non-endable for ever: e.g. a dead borrow
  $#tmutb($emptyset$, $#tshrb($beta$, $#tu32$)$, $#tshrb($beta$, $#tu32$)$)$ widened to
  $#tmutb($emptyset$, $#tshrb($beta$, $#tu32$)$, $#tshrb($emptyset$, $#tu32$)$)$ with $beta$
  frozen, which would prevent ending the fresh lifetime introduced by
  `Eval-CallPtr-Body-Return`. On the loan side, the given-back value is
  reshaped to the latest future type, hence the condition
  $#pendablesource($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#platest($tau_f$, $tau_s$)$)$, at the position of the loan. For (cyclic) reserved borrows, the latest type becomes
  the content of a mutable borrow, hence
  $#plftfilter($Gamma$, $beta_0$, $Alpha$)$.
]

Reorganization is closed under reflexivity and transitivity.

The premise $#jallvalid($Gamma$, $Omega'$)$ of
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
      $#jread($Omega$, $pi_b$, $#avcmb($ell$, $Alpha_c$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$)
        quad #jread($Omega$, $pi_l$,
          $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$)$,
      $Alpha_c subset.eq Alpha'_c
        quad forall gamma^? in Alpha'_c, thin #plftvalid($#lhext($Gamma$, $Omega$)$, $gamma^?$)$,
      $#jwrite($Omega$, $pi_b$,
          $#avcmb($ell$, $Alpha'_c$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$, $Omega_1$)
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
        quad forall gamma^? in Alpha'_c, thin #plftvalid($#lhext($Gamma$, $Omega$)$, $gamma^?$)$,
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
every lifetime stored directly in an #llbca value and every free lifetime of its
embedded BC types (bound lifetimes are left unchanged). The notation $sigma(Omega)$ applies this operation to every bound value and pointwise to $#eup($Omega$)$,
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
      $alpha in.not {#phidden($Omega$)}
        quad beta in.not {#phidden($Omega$)}$,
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
      $#jallvalid($Gamma$, $Omega'$)
        quad #pvariantsvalid($Gamma$, $Omega'$)$,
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
      $#pnooutlivefrozen($Gamma$, $Alpha$)$,
      $#pendabledyingenv($cal(D)$, $Delta$, $#lkill($Gamma$, $Alpha$)$, $Omega$)$,
      $#jreorgend($cal(D)$, $Delta$, $#lhext($#lkill($Gamma$, $Alpha$)$, $Omega$)$, $Omega$, $Omega_e$)$,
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
      $#jwrite($Omega$, $pi'$, $#avite($s$, $#lltrue$, $v$, $tau'$, $tau'$)$, $Omega'$)$,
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
      $#jwrite($Omega$, $pi'$, $#avite($s$, $#llfalse$, $v$, $tau'$, $tau'$)$, $Omega'$)$,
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
  & quad exists pi_b thin beta^? thin tau_(p,0) thin tau_p thin tau_(c,0) thin tau_c thin v_c. \
  & quad #jread($Omega$, $pi_b$, $#avcmb($ell$, $Alpha_c$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$)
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
          $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v^?$)$)$,
      $#jwrite($Omega$, $pi$,
        $#avdmb($emptyset$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v^?$)$, $Omega'$)$,
      $#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-PinnedMutableBorrow-Reset],
      $#jread($Omega$, $pi$,
          $#avpmb($ell$, $alpha_0$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_c$, $v_c$)$)
        quad Gamma tack.r #ldead($beta^?$)$,
      $#jwrite($Omega$, $pi$,
        $#avpmb($ell$, $alpha_0$, $emptyset$, $tau_(p,0)$, $tau_p$, $tau_c$, $v_c$)$, $Omega'$)$,
      $#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-DeadSharedBorrow],
      $#jread($Omega$, $pi$,
          $#avdsb($alpha^?$, $tau_0$, $tau$, $v^?$)$)$,
      $#jwrite($Omega$, $pi$,
        $#avdsb($emptyset$, $tau_0$, $tau$, $v^?$)$, $Omega'$)$,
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
        $#avdsb($emptyset$, $tau_0$, $tau$, $#pnone$)$, $Omega'$)$,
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
          $#avdmb($emptyset$, $tau_(p,0)$, $tau_p$, $#psharedcore($v_c$)$, $#tobc($v_c$)$, $#pnone$)$,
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
        $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$)$,
      $#jwrite($Omega$, $pi$,
        $#avcmb($ell$, $Alpha_c$, $emptyset$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$, $Omega'$)$,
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
          $#avcmb($ell$, $Alpha_c$, $emptyset$, $tau_(p,0)$, $tau_p$,
            $#psharedcore($v_c$)$, $#tobc($v'_c$)$, $v'_c$)$, $Omega'$)$,
      $#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-PinnedMutableBorrow-Kill],
      $#jread($Omega$, $pi_b$,
          $#avpmb($ell$, $alpha_0$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_c$, $v_c$)$)
        quad #jread($Omega$, $pi_l$,
          $#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha_l$, $tau_f$, $tau_s$)$)
        quad #kw("disjoint") (pi_b, pi_l)$,
      $Gamma tack.r #ldead($alpha_0$)
        quad ((Gamma tack.r alpha_l) and alpha'_l = alpha_l
          or (Gamma tack.r #ldead($alpha_l$))
            and alpha'_l = emptyset)$,
      $#jwrite($Omega$, $pi_b$,
          $#avdmb($emptyset$, $tau_(p,0)$, $tau_p$, $#psharedcore($v_c$)$, $tau_c$, $#pnone$)$,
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
      name: [ReorgEnd-PinnedMutableBorrow-Cyclic],
      $#jread($Omega$, $pi_b$,
          $#avpmb($ell$, $alpha_0$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_c$, $v_c$)$)
        quad #jread($Omega$, $pi_b pconcat [*] pconcat pi_l$,
          $#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha_l$, $tau_f$, $tau_s$)$)$,
      $Gamma tack.r #ldead($alpha_0$)
        quad ((Gamma tack.r alpha_l) and alpha'_l = alpha_l
          or (Gamma tack.r #ldead($alpha_l$))
            and alpha'_l = emptyset)$,
      $#jwritety($v_c$, $pi_l$,
        $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha'_l$, $tau_f$, $tau_s$)$, $v'_c$)$,
      $#jwrite($Omega$, $pi_b$,
          $#avcmb($ell$, $Alpha_c$, $emptyset$, $tau_(p,0)$, $tau_p$,
            $#psharedcore($v_c$)$, $tau_c$, $v'_c$)$, $Omega'$)$,
      $#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-CyclicMutableBorrow],
      $#jread($Omega$, $pi_b$, $#avcmb($ell$, $Alpha_c$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$)
        quad #jread($Omega$, $pi_l$,
          $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$)
        quad #kw("disjoint") (pi_b, pi_l)$,
      $#jwrite($Omega$, $pi_b$,
          $#avdmb($emptyset$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#pnone$)$,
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
        $#avdmb($emptyset$, $tau_(b,0)$, $tau_b$, $tau_p$, $#platest($tau_p$, $tau'_s$)$, $#pnone$)$, $v'_c$)$,
      $#psubtyped_val_sequence($cal(D)$, $Delta$, $Gamma$,
        $#plftfilter($Gamma$, $beta_0$, $Alpha_c$)$,
        $#loansOf($Omega$)$, $v'_c$, $tau_p :: tau'_s$, $v_p$)$,
      $#jread($Omega$, $pi_"src"$, $v_"src"$)
        quad #jouterloans($Gamma$, $Omega$, $emptyset$, $pi_"src"$, $v_"src"$, $P_"src"$,
          $Alpha_l$, $pi_l$)$,
      $#psubtyped_val_sequence($cal(D)$, $Delta$, $Gamma$, $Alpha_l$,
        $#loansOf($Omega$)$, $v_p$, $tau_f :: tau_s$, $v_f$)$,
      $beta'_l = #pendc($Gamma$, $beta_l$)$,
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
      $alpha'^? = #pendc($Gamma$, $alpha^?$)$,
      $beta'^? = #pendc($Gamma$, $beta^?$)$,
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
      $alpha'^? = #pendc($Gamma$, $alpha^?$)$,
      $beta'^? = #pendc($Gamma$, $beta^?$)$,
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

ReorgEnd-PinnedMutableBorrow-Kill and ReorgEnd-PinnedMutableBorrow-Cyclic are
ReorgEnd-MutableBorrow-Kill and ReorgEnd-MutableBorrow-Cyclic, except that the dead borrow keeps
the stored view $tau_c$.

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

= Self-referential values <sec-llbca-hidden>

*Hidden lifetimes.* The hidden lists record the lifetimes that BC has hidden: they are not in
$Gamma$, and they are global names. We write $#phidden($v$)$ for the concatenation of the hidden
lists of the ADT values in $v$,
$
  #phidden($#avadt($Tau$, $n$, $#kw("cons")$, $(#ov($alpha^?$), theta_0)^?$, $#ov($tau$)$, $#ov($upsilon_k$)$, $#ov($eta$)$, $zeta^?$, $phi$)$)
    ::= #ov($eta$) #pconcat #kw("concat")_k #phidden($upsilon_k$),
$
the other values concatenating the hidden lists of their child values (including those below
borrows, loans and bottoms), and $#phidden($Omega$)$ for the concatenation over all the bindings
of $Omega$ (named and anonymous, in every frame). The environment-level judgements and predicates
$#jallvalid($Gamma$, $Omega$)$, $#pnolft($Gamma$, $Omega$)$, $#pouterfrozen($Gamma$, $Omega$)$, $#jplaceg($Gamma$, $Omega$, $p$, $k$, $w$, $pi$)$, the place evaluations of Rv-SharedBorrow-Borrow
and Rv-SharedBorrow-Loan, the enlargement of cyclic sets,
$#pendabledyingenv($cal(D)$, $Delta$, $Gamma$, $Omega$)$ and the lifts of the lifetime-ending
judgement and of subtyping to environments use the _hidden extension_ $#lhext($Gamma$, $Omega$)$
(@sec-llbca-hidden-ext). $#plfts($v$)$ also collects the hidden lists and fold anchors of $v$.

*Anchors and protection.* $#panchors($v$)$ collects the pairs $zeta <= eta$ of the ADT values of
$v$ with fold anchor $zeta$ and $eta$ in their hidden list,
$
  #panchors($#avadt($Tau$, $n$, $#kw("cons")$, $(#ov($alpha^?$), theta_0)^?$, $#ov($tau$)$, $#ov($upsilon_k$)$, $#ov($eta$)$, $zeta^?$, $phi$)$)
    ::= {zeta <= eta | zeta^? = zeta, eta in #ov($eta$)} union union.big_k #panchors($upsilon_k$),
$
the other values taking the union over their child values (including those below borrows, loans
and bottoms); $#panchors($Omega$)$ is the union over all the bindings of $Omega$. For a set $Z$ of
lifetimes, $#preach($Omega$, $Z$)$ is the least set $R subset.eq #phidden($Omega$)$ such that
$(zeta <= eta) in #panchors($Omega$)$, $eta in #phidden($Omega$)$ and $zeta in Z union R$ imply
$eta in R$; $#pprot($Gamma$, $Omega$) = #preach($Omega$, $Gamma.#kw("live")$)$ and
$#pfrz($Gamma$, $Omega$) = #preach($Omega$, $Gamma.#kw("frozen")$)$. The _hidden anchor chain_
$#pchain($Omega$, $alpha_0$)$ is the least set of lifetimes of $#phidden($Omega$)$ containing every
hidden $zeta$ with $(zeta <= eta) in #panchors($Omega$)$ for $eta = alpha_0$ or
$eta in #pchain($Omega$, $alpha_0$)$. The _hidden extension_ $#lhext($Gamma$, $Omega$)$ adds the
hidden lifetimes as live lifetimes, the anchor pairs whose anchor is live or hidden and the upward
hidden constraints of $#eup($Omega$)$ whose shorter endpoint is hidden and whose longer endpoint is
live and not hidden as constraints, and
freezes the hidden lifetimes reached from a frozen lifetime:
#figure(
  $
    #lhext($Gamma$, $Omega$) ::= {& #kw("live") = Gamma.#kw("live") union #phidden($Omega$),
      #kw("frozen") = Gamma.#kw("frozen") union #pfrz($Gamma$, $Omega$), \
      & #kw("constraints") = Gamma.#kw("constraints") union {zeta <= eta in #panchors($Omega$) |
        zeta in Gamma.#kw("live") union #phidden($Omega$)} \
      & quad union {eta <= alpha in #eup($Omega$) |
        eta in #phidden($Omega$) and alpha in Gamma.#kw("live") and alpha in.not #phidden($Omega$)}}
  $,
  caption: [The hidden extension],
) <sec-llbca-hidden-ext>
BC never sees $#lhext($Gamma$, $Omega$)$; the premises of the rules that read $Gamma$ directly
(its live, frozen and constrained lifetimes, freshness, kills and orderings of contexts) read the
stored $Gamma$.
A path is _pinnable for $alpha_0$_ in $Omega$ when it lies in a named binding and enters no content
of a bottom, dead borrow, PMB, CMB, CRL, VML or reserved loan with $#kw("res") = #llfalse$, and no field of an
ADT value whose hidden list contains $alpha_0$ or a lifetime of $#pchain($Omega$, $alpha_0$)$.

We overload $#plftsnl($v$)$ to #llbca values: the lifetimes stored in $v$ and the free lifetimes
of the BC types stored in $v$, except those of layout annotations:
$
  #plftsnl($#avadt($Tau$, $n$, $#kw("cons")$, $(#ov($alpha^?$), theta_0)^?$, $#ov($tau_j$)$, $#ov($upsilon_k$)$, $#ov($eta$)$, $zeta^?$, $phi$)$)
    ::= & (#kw("if") thin #kw("cons") thin #kw("then") thin emptyset thin #kw("else")
      thin #plftsnl($(#ov($alpha^?$), theta_0)^?$) union union.big_j #plftsnl($tau_j$)) \
    & union {#ov($eta$)} union #plfts($zeta^?$) union union.big_k #plftsnl($upsilon_k$) \
  #plftsnl($#pnone$) ::= & emptyset \
  #plftsnl($#psome($(#ov($alpha^?$), theta_0)$)$) ::= & #plfts($#ov($alpha^?$)$) union #plftsnl($theta_0$) \
  #plftsnl($#avbot($v^?$, $tau$)$) ::= & #plftsnl($v^?$) \
  #plftsnl($#avvariants($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_k$)$, $V$)$) ::= &
    union.big_(m, #vlookup($V$, $m$) = #psome($#ov($mu_l$)$)) union.big_l #plftsnl($mu_l$)
    union union.big_k #plftsnl($upsilon_k$)
$
and the other values recurse structurally; $#plftsnl($Omega$)$ is the union over all the bindings
of $Omega$. For an injective $rho : #kw("Lifetime") arrow #kw("Lifetime")$, $#prename($rho$, $v$)$
is $rho(v)$ (@sec-llbca-reorganizations) except that the layout annotations, including those of
the BC types stored in $v$, are left unchanged:
$
  #prename($rho$, $#avbot($v^?$, $tau$)$) &::= #avbot($#prename($rho$, $v^?$)$, $tau$) \
  #prename($rho$, $#avadt($Tau$, $n$, $#lltrue$, $#pnone$, $#ov($tau$)$, $#ov($upsilon_k$)$, $#ov($eta$)$, $zeta^?$, $phi$)$)
    &::= #avadt($Tau$, $n$, $#lltrue$, $#pnone$, $#ov($tau$)$, $#ov($#prename($rho$, $upsilon_k$)$)$,
      $#ov($rho(eta)$)$, $rho(zeta^?)$, $phi$) \
  #prename($rho$, $#tbot($tau$)$) &::= #tbot($tau$) \
  #prename($rho$, $#tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_k$)$)$)
    &::= #tcons($Tau$, $n$, $#ov($tau$)$, $#ov($#prename($rho$, $upsilon_k$)$)$)
$
where the last two equations apply to the BC types stored in $v$. It is lifted pointwise to lists
of values and to $Omega$ (every binding and $#eup($Omega$)$).

*No shared place:* on #llbca environments, $#pnoshared($Omega$, $pi$)$ states that $pi$ enters
no shared loan:
$
  #pnoshared($Omega$, $pi$) ::= forall pi' thin #kw("vis") thin ell thin alpha^? thin v. thin
    #jread($Omega$, $pi'$, $#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$)$)
    arrow.r.double not (pi' pconcat [#ploan] prec.eq pi)
$

*Folding a value:* $#jfoldv($cal(D)$, $Delta$, $Gamma$, $zeta^?$, $#ov($gamma_l$)$, $v$, $v'$)$
is BC's _Fold-Cons_ on values; the fields are typed in $#lkill($Gamma$, $zeta^?$)$ and
$zeta^?$ becomes the fold anchor.

#figure(
  $ #nrule(
    name: [Fold-Value],
    $#dlookup($cal(D)$, $Tau$) = T_d
      quad n < #dfield($T_d$, "constructors").#kw("length")$,
    $#ov($alpha'^?_i$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length")$,
    $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
      quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
    $#ov($gamma_l$).#kw("length") = #dconsexists($T_d$, $n$).#kw("length")
      quad #pnodup($#ov($gamma_l$)$)$,
    $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha'^?_i,
      #dat($T_d$, "typeVars", $j$) |-> tau'_j,
      #dconsexistsat($T_d$, $n$, $l$) |-> gamma_l}$,
    $#ov($upsilon_k$).#kw("length") = #dcons($T_d$, $n$).#kw("fields").#kw("length")$,
    $forall k. quad #phas_type($cal(D)$, $Delta$, $#lkill($Gamma$, $zeta^?$)$, $emptyset$, $upsilon_k$,
      $#tsubst($sigma$, dconsfield($T_d$, $n$, $k$))$)
      quad phi arrow.l.r.double zeta^? != emptyset$,
    $#jfoldv($cal(D)$, $Delta$, $Gamma$, $zeta^?$, $#ov($gamma_l$)$,
      $#avadt($Tau$, $n$, $#lltrue$, $#pnone$, $#ov($tau_j$)$, $#ov($upsilon_k$)$, $[]$, $emptyset$, $#llfalse$)$,
      $#avadt($Tau$, $n$, $#llfalse$, $(#psome($(#ov($alpha'^?_i$), #tadt[$Tau$][$#ov($alpha'^?_i$)$][$#ov($tau'_j$)$])$))$, $#ov($tau'_j$)$, $#ov($upsilon_k$)$,
        $#ov($gamma_l$)$, $zeta^?$, $phi$)$)$,
  ) $,
  caption: [Folding an #llbca value],
)

*Reorganization rules for self-referential values.* The following rules are reorganization rules
(@sec-llbca-reorganizations).

#[
  #show figure: set block(breakable: true)
  #figure(
    grid(
      columns: 1,
      row-gutter: 1.5em,
    $ #nrule(
      name: [Reorg-Fold],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $v$, $pi$)
        quad #jfoldv($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#ov($gamma_l$)$, $v$, $v'$)$,
      ${#ov($gamma_l$)} subset.eq Gamma.#kw("live")
        quad {#ov($gamma_l$)} inter Gamma.#kw("frozen") = emptyset$,
      $forall (alpha <= beta) in Gamma.#kw("constraints"), thin
        alpha != beta arrow.r.double beta in.not {#ov($gamma_l$)}
        quad forall (eta <= alpha) in #eup($Omega$), thin alpha in.not {#ov($gamma_l$)}$,
      $#jwrite($Omega$, $pi$, $v'$, $Omega_w$)
        quad U = {gamma <= alpha in Gamma.#kw("constraints") |
          gamma in {#ov($gamma_l$)} and alpha != gamma}$,
      $Omega' = #ewithup($Omega_w$, $#eup($Omega$) union U$)
        quad Gamma' = #lkill($Gamma$, ${#ov($gamma_l$)}$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-Unfold],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$,
        $#avadt($Tau$, $0$, $#llfalse$, $(#psome($(#ov($alpha^?$), theta_0)$))$, $#ov($tau$)$, $#ov($upsilon$)$,
          $#ov($eta_l$)$, $zeta^?$, $phi$)$, $pi$)
        quad #lhext($Gamma$, $Omega$) tack.r #ldead($zeta^?$)$,
      $#dlookup($cal(D)$, $Tau$) = T_d
        quad #dfield($T_d$, "constructors").#kw("length") = 1$,
      $#pfreshv($#ov($eta_l$).#kw("length")$, $#ov($gamma_l$)$,
        $#plfts($Gamma$) union (#plftsnl($Omega$) without {#ov($eta_l$)})$)
        quad rho = {eta_l |-> gamma_l}$,
      $U = {gamma <= beta in #eup($(#prename($rho$, $Omega$))$) | gamma in {#ov($gamma_l$)}}
        quad Gamma' = #lextend($Gamma$, $#ov($gamma_l$)$, $U$)$,
      $#jwrite($(#prename($rho$, $Omega$))$, $pi$,
        $#avadt($Tau$, $0$, $#lltrue$, $#pnone$, $#ov($tau$)$, $#prename($rho$, $#ov($upsilon$)$)$, $[]$, $emptyset$, $#llfalse$)$,
        $Omega_w$)
        quad Omega' = #ewithup($Omega_w$, $#eup($(#prename($rho$, $Omega$))$) without U$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-Forget-MutableBorrow],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$,
        $#avmb($ell$, $beta_0$, $beta$, $tau_(p,0)$, $tau_p$, $v_0$)$, $pi$)$,
      $#ov($Pi_k$).#kw("length") = #ov($#ov($gamma$)_k$).#kw("length") = n
        quad H = {#ov($gamma$)_0 #pconcat dots #pconcat #ov($gamma$)_(n-1)}$,
      $forall k < n. quad #pnoborrowloanpath($v_k$, $Pi_k$)
        quad #jreadty($v_k$, $Pi_k$, $u_k$)
        quad #jfoldv($cal(D)$, $Delta$, $Gamma$, $beta$, $#ov($gamma$)_k$, $u_k$, $u'_k$)
        quad #jwritety($v_k$, $Pi_k$, $u'_k$, $v_(k+1)$)$,
      $forall k < n. quad #ov($gamma$)_k != []$,
      $#pnodup($#ov($gamma$)_0 #pconcat dots #pconcat #ov($gamma$)_(n-1)$)
        quad H subset.eq Gamma.#kw("live")
        quad H inter Gamma.#kw("frozen") = emptyset
        quad beta in.not H$,
      $forall (alpha <= alpha') in Gamma.#kw("constraints"), thin
        alpha != alpha' arrow.r.double alpha' in.not H
        quad forall (eta <= alpha) in #eup($Omega$), thin alpha in.not H$,
      $#jwrite($Omega$, $pi$,
        $#avbot($#psome($#avmb($ell$, $beta_0$, $beta$, $tau_(p,0)$, $tau_p$, $v_n$)$)$,
          $#tmutb($beta$, $tau_p$, $#tobc($v_0$)$)$)$, $Omega_w$)$,
      $U = {gamma <= alpha in Gamma.#kw("constraints") | gamma in H and alpha != gamma}
        quad Omega' = #ewithup($Omega_w$, $#eup($Omega$) union U$)$,
      $Gamma' = #lextendc($#lkill($Gamma$, $H$)$, ${beta <= alpha | (gamma <= alpha) in U}$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-RenameHidden],
      $rho : #kw("Lifetime") arrow #kw("Lifetime")
        quad #kw("injective") thin rho
        quad forall alpha in #plfts($Gamma$), thin rho(alpha) = alpha$,
      $forall x thin v thin alpha. thin (#ebinding($x$, $v$)) in #ebindings($Omega$)
        and alpha in #plftsnl($#tobc($v$)$) arrow.r.double rho(alpha) = alpha$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma$, $#prename($rho$, $Omega$)$)$,
    ) $,
    $ #nrule(
      name: [Reorg-EndDeadSharedBorrow],
      $#jread($Omega$, $pi$, $#avsb($ell$, $alpha_0$, $tau_0$, $emptyset$, $tau$)$)
        quad #jwrite($Omega$, $pi$, $#avdsb($emptyset$, $tau_0$, $tau$, $#pnone$)$, $Omega'$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-PinDeadMutableBorrow],
      $#jread($Omega$, $pi$, $#avmb($ell$, $alpha_0$, $emptyset$, $tau_(p,0)$, $tau_p$, $v_c$)$)$,
      $cal(D), #tobc($Delta$), #lhext($Gamma$, $Omega$), emptyset tack.r #tobc($v_c$) <= tau_p$,
      $#jwrite($Omega$, $pi$,
        $#avpmb($ell$, $alpha_0$, $emptyset$, $tau_(p,0)$, $tau_p$, $#tobc($v_c$)$, $v_c$)$, $Omega'$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    ),
    caption: [#llbca reorganization rules for self-referential values],
  ) <fig-llbca-reorg-hidden>
]

Reorg-Fold and Reorg-Forget-MutableBorrow remove the hidden lifetimes from $Gamma$.
Reorg-Unfold reveals them under the names that BC chooses, renaming them in all of $Omega$.
Reorg-Forget-MutableBorrow folds only constructors with existential lifetimes, so that a folded
value with a fold anchor has hidden lifetimes, and only at borrow-free paths, as BC:
$#pnoborrowloanpath($v$, $Pi$)$ holds when $Pi$ goes through boxes, tuple fields and fields of
constructor applications ($#kw("cons") = #lltrue$) only.
Reorg-RenameHidden renames, in all of $Omega$, lifetimes that BC does not see (in particular
the hidden ones), away from the names BC is about to choose.
Reorg-CollapseLifetimes does not collapse hidden lifetimes, which keeps them pairwise distinct.
Reorg-EndDeadSharedBorrow ends a shared borrow that BC sees as dead
($#tshrb($emptyset$, $tau$)$) without changing its BC view.
Reorg-PinDeadMutableBorrow turns a dead mutable borrow whose kill-step holds into a pinned one.

*Well-formed ADT values.* The local well-formedness of an ADT value is:
$
& #plocalwf($cal(D)$, $Delta$, $Gamma$, $Alpha$,
  $#avadt($Tau$, $n$, $#kw("cons")$, $(#ov($alpha^?$), theta_0)^?$, $#ov($tau_j$)$, $#ov($upsilon_k$)$, $#ov($eta_l$)$, $zeta^?$, $phi$)$, $b$) ::= \
& quad exists T_d. thin #dlookup($cal(D)$, $Tau$) = T_d
  and (#kw("cons") arrow.l.r.double (#ov($alpha^?$), theta_0)^? = #pnone)
  and (forall #ov($alpha'^?_i$), theta'_0. thin (#ov($alpha^?$), theta_0)^? = #psome($(#ov($alpha'^?_i$), theta'_0)$) arrow.r.double
    #ov($alpha'^?_i$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length") \
& quad quad and (exists #ov($alpha^?_(0,i)$), #ov($tau_(0,j)$). thin theta'_0 = #tadt[$Tau$][$#ov($alpha^?_(0,i)$)$][$#ov($tau_(0,j)$)$]
      and #ov($alpha^?_(0,i)$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length")
      and #ov($tau_(0,j)$).#kw("length") = #dfield($T_d$, "typeVars").#kw("length")) \
& quad quad and #pwellformed($cal(D)$, $#tobc($Delta$)$, $theta'_0$)
    and cal(D), #tobc($Delta$), Gamma tack.r theta'_0 ssubtype #tadt[$Tau$][$#ov($alpha'^?_i$)$][$#ov($tau_j$)$]) \
& quad and #ov($tau_j$).#kw("length") = #dfield($T_d$, "typeVars").#kw("length")
  and n < #dfield($T_d$, "constructors").#kw("length") \
& quad and (#kw("cons") arrow.r.double #ov($eta_l$) = [] and zeta^? = emptyset and not phi)
  and (not #kw("cons") arrow.r.double #ov($eta_l$).#kw("length") = #dconsexists($T_d$, $n$).#kw("length")
    and #pnodup($#ov($eta_l$)$) and (zeta^? != emptyset arrow.r.double #ov($eta_l$) != [])) \
& quad and #kw("let") thin #ov($alpha^?_i$) = (#kw("if") thin #kw("cons") thin #kw("then") thin
    [emptyset, ..., emptyset] thin #kw("else") thin #ov($alpha^?$)),
  thin #ov($gamma^?_l$) = (#kw("if") thin #kw("cons") thin #kw("then") thin
    [emptyset, ..., emptyset] thin #kw("else") thin #ov($eta_l$)), \
& quad quad #ov($tau^"f"_k$) = #dfieldtypes($T_d$, $n$, $#ov($alpha^?_i$)$, $#ov($tau_j$)$, $#ov($gamma^?_l$)$)
  thin #kw("in") \
& quad quad #ov($upsilon_k$).#kw("length") = #ov($tau^"f"_k$).#kw("length")
  and (forall k. thin cal(D) tack.r upsilon_k ~ tau^"f"_k) \
& quad quad and (not #kw("cons") arrow.r.double forall k. thin
    #phas_type($cal(D)$, $Delta$, $#lkill($Gamma$, $zeta^?$)$, $Alpha$, $upsilon_k$, $tau^"f"_k$)) \
& quad quad and (forall k. thin #plocalwf($cal(D)$, $Delta$, $Gamma$, $Alpha$, $upsilon_k$, $b$))
  and (forall j. thin #pwellformed($cal(D)$, $#tobc($Delta$)$, $tau_j$))
$
*Well-formed sets of variants.* The local well-formedness of a set of variants is:
$
& #plocalwf($cal(D)$, $Delta$, $Gamma$, $Alpha$,
  $#avvariants($Tau$, $n$, $#ov($tau_j$)$, $#ov($upsilon_k$)$, $V$)$, $b$) ::= \
& quad #vlookup($V$, $n$) = #pnone and exists T_d. thin #dlookup($cal(D)$, $Tau$) = T_d
  and n < #dfield($T_d$, "constructors").#kw("length") \
& quad and #kw("let") thin #ov($tau^"f"_k$) = #dfieldtypes($T_d$, $n$, $[emptyset, ..., emptyset]$,
    $#ov($tau_j$)$) thin #kw("in") \
& quad quad #pwellformed($cal(D)$, $#tobc($Delta$)$,
    $#tvariantsset($Tau$, $#ov($tau_j$)$, $V[n |-> #ov($tau^"f"_k$)]$)$) \
& quad quad and #ov($upsilon_k$).#kw("length") = #ov($tau^"f"_k$).#kw("length")
  and (forall k. thin cal(D) tack.r upsilon_k ~ tau^"f"_k)
  and (forall k. thin #plocalwf($cal(D)$, $Delta$, $Gamma$, $Alpha$, $upsilon_k$, $b$))
$
The other variants $V$ are well formed as in BC's WellFormed-Variants, the position $n$ of the
actual constructor being read at its declared field types: in particular
$V.#kw("length") = #dfield($T_d$, "constructors").#kw("length")$, so $n < V.#kw("length")$, and
$#tobc($dot$)$ shows the field values of the actual constructor at the position $n$ of $V$. The
BC view of a well-formed set of variants is therefore a well-formed BC set of variants which has the
entry of its actual constructor.

The simulation invariant checks the local well-formedness of the bindings of $Omega$, and the
links between the loans and the borrows of $Omega$, in
$#lhext($Gamma$, $Omega$)$.

*Hidden fold anchors:* $#panchorshidden($v$)$ states that the ADT values of $v$ with a fold
anchor lie below a bottom, invisible to BC:
$
  #panchorshidden($#avadt($Tau$, $n$, $#kw("cons")$, $(#ov($alpha^?$), theta_0)^?$, $#ov($tau$)$, $#ov($upsilon_k$)$, $#ov($eta$)$, $zeta^?$, $phi$)$)
    &::= zeta^? = emptyset and forall k. thin #panchorshidden($upsilon_k$) \
  #panchorshidden($#avbot($v^?$, $tau$)$) &::= top
$
the other values requiring it of their child values (including those below borrows and loans).

*Well-formed hidden lifetimes:* the hidden lifetimes are pairwise distinct, are not lifetimes of
$Gamma$, and occur in no BC view of a named binding outside its layout annotations; the fold
anchors of every binding are hidden:
$
  #phiddenwf($Gamma$, $Omega$) ::= & #pnodup($#phidden($Omega$)$)
    and {#phidden($Omega$)} inter #plfts($Gamma$) = emptyset \
    & and forall x thin v. thin (#ebinding($x$, $v$)) in #ebindings($Omega$) arrow.r.double
      {#phidden($Omega$)} inter #plftsnl($#tobc($v$)$) = emptyset \
    & and forall b thin v. thin (#ebinding($b$, $v$)) in #ebindings($Omega$) arrow.r.double
      #panchorshidden($v$)
$
The upward hidden constraints $#eup($Omega$)$ satisfy the separate simulation-invariant conjunct
$#pupwf($Gamma$, $Omega$)$:
$
  #pupwf($Gamma$, $Omega$) ::=
    & (forall (eta <= alpha) in #eup($Omega$). thin
        eta in {#phidden($Omega$)} and alpha in Gamma.#kw("live")) \
    & and (forall (eta <= alpha) in #eup($Omega$). thin forall beta. thin
        #jlftle($Gamma$, $alpha$, $beta$) arrow.r.double
        forall x thin v. thin (#ebinding($x$, $v$)) in #ebindings($Omega$) arrow.r.double
          beta in.not #plftsnl($#tobc($v$)$)) \
    & and (forall beta in Gamma.#kw("live"). thin forall (eta <= alpha) in #eup($Omega$). thin
        eta in #preach($Omega$, ${beta}$) arrow.r.double #jlftle($Gamma$, $beta$, $alpha$))
$
Both are conjuncts of the simulation invariant. The fold anchors are _acyclic_ when
$
  #panchorsacyclic($Omega$) ::= "the relation" {(zeta, eta) | (zeta <= eta) in #panchors($Omega$)}
    "has no cycle"
$

*Visible positions:* a path $pi$ is _visible_ in $Omega$ when it lies in a named binding and
every value strictly above it along $pi$ converts, through $#tobc($dot$)$, the child value that
$pi$ enters. So a visible path enters no content of a bottom, of a VML, ARB, ARL, CMB, PMB or CRL, of
a type-variable value or of a reserved loan with $#kw("res") = #llfalse$, and no field of a folded
ADT value. It may enter a field of a set of variants
#avvariants($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon$)$, $V$) only when $n < V.#kw("length")$:
$#tobc($dot$)$ shows the field values of the actual constructor at the position $n$ of $V$,
which exists in a well-formed set of variants. A path is _visible up to folded values_ when the same holds, except that it may enter
fields of folded ADT values. A path is _revealable_ when it is visible up to folded values, except
that it may also enter the content of an ARB.

*Initial lifetimes that BC sees:* $#pinitlfts($v$)$ collects the initial lifetimes of the borrows
and loans of $v$ at the positions that $#tobc($v$)$ converts, except those of pinned mutable
borrows and those of shared, reserved and cyclic reserved borrows whose current lifetime is
$emptyset$:
$
  #pinitlfts($#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v_c$)$)
    &::= {alpha_0} union #pinitlfts($v_c$) \
  #pinitlfts($#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$)
    &::= {alpha_0} \
  #pinitlfts($#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$)
    &::= {alpha_0} \
  #pinitlfts($#avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$)
    &::= #kw("if") thin alpha^? = emptyset thin #kw("then") thin emptyset
      thin #kw("else") thin {alpha_0} \
  #pinitlfts($#avrb($#kw("res")$, $ell$, $alpha_0$, $alpha$, $tau_p$, $tau_s$,
      $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$)$)
    &::= {alpha_0} union (#kw("if") thin beta^? = emptyset thin #kw("then") thin emptyset
      thin #kw("else") thin {beta_0}) \
  #pinitlfts($#avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$)$)
    &::= #kw("if") thin beta^? = emptyset thin #kw("then") thin emptyset
      thin #kw("else") thin {beta_0} \
  #pinitlfts($#avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
      $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$)
    &::= {alpha_0, beta_0} union (#kw("if") thin #kw("res") thin #kw("then") thin #pinitlfts($v_c$)
      thin #kw("else") thin emptyset) \
  #pinitlfts($#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$)
    &::= {beta_0}
$
the other values (pinned mutable borrows included) taking the union over the child values that
$#tobc($dot$)$ converts; for a set of variants
#avvariants($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon$)$, $V$), these are its field values $#ov($upsilon$)$
when $n < V.#kw("length")$, and none otherwise (as for visible positions).

*Pinned dependents:* every hidden initial lifetime that BC sees in a named binding is protected,
so is the initial lifetime of every mutable borrow at a position pinnable for it, and in the
current frame so is the hidden current view lifetime of every live mutable borrow at a position
pinnable for it:
$
  & #phiddenpinned($Gamma$, $Omega$) ::=
    (forall x thin v. thin (#ebinding($x$, $v$)) in #ebindings($Omega$)
    arrow.r.double {#phidden($Omega$)} inter #pinitlfts($v$) subset.eq #pprot($Gamma$, $Omega$)) \
  & quad and (forall pi thin ell thin alpha_0 thin alpha^? thin tau_(p,0) thin tau_p thin w. thin
    #jread($Omega$, $pi$, $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $w$)$)
    and pi "is pinnable for" alpha_0 "in" Omega \
  & quad quad and alpha_0 in {#phidden($Omega$)} arrow.r.double alpha_0 in #pprot($Gamma$, $Omega$)) \
  & quad and (forall pi thin ell thin alpha_0 thin alpha thin tau_(p,0) thin tau_p thin w. thin
    #jread($Omega$, $pi$, $#avmb($ell$, $alpha_0$, $alpha$, $tau_(p,0)$, $tau_p$, $w$)$)
    and pi "lies in the current frame of" Omega \
  & quad quad and pi "is pinnable for" alpha "in" Omega
    and alpha in {#phidden($Omega$)} arrow.r.double alpha in #pprot($Gamma$, $Omega$))
$

*Pinned links:* every pinned mutable borrow has a matching mutable loan, whose base future type
types its content:
$
  & #ppinnedlinks($cal(D)$, $Delta$, $Gamma$, $Omega$) ::=
    forall pi_b thin ell thin alpha_0 thin beta^? thin tau_(p,0) thin tau_p thin tau_c thin v_c. thin
    #jread($Omega$, $pi_b$, $#avpmb($ell$, $alpha_0$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_c$, $v_c$)$) arrow.r.double \
  & quad exists pi_l thin #kw("vis") thin alpha_l thin tau_f thin tau_s. thin
    #jread($Omega$, $pi_l$, $#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha_l$, $tau_f$, $tau_s$)$) \
  & quad and cal(D), #tobc($Delta$), #lhext($Gamma$, $Omega$), emptyset tack.r tau_p <= tau_f
    and #phas_type($cal(D)$, $Delta$, $#lhext($Gamma$, $Omega$)$, $emptyset$, $v_c$, $tau_f$)
$
The matching borrow of a mutable loan may be a pinned mutable borrow.

*Weakening:* $Gamma'$ _weakens_ $Gamma$ when it derives every stored constraint of $Gamma$ and every lifetime
not live in $Gamma$ is dead in $Gamma'$:
$
  #jlftctxweak($Gamma$, $Gamma'$) ::=
    (forall c in Gamma.#kw("constraints"). thin Gamma' tack.r c)
    and (forall x. thin x in.not Gamma.#kw("live") arrow.r.double Gamma' tack.r #ldead($x$))
$

*Dead forms:* for a list $H$ of held operand values, $Omega_H$ is $Omega$ with the values of $H$ pushed as
anonymous bindings ($#econsanon($v_1$, $dots.c, #econsanon($v_n$, $Omega$)$)$ for $H = [v_1, dots.c, v_n]$). A dead
mutable borrow of the current frame, not inside a folded value hiding its initial lifetime or a lifetime of its
anchor chain, lying in a named binding or in a held value, has its give-back typing in every weakening of
$Gamma$ that makes the named bindings and the held values endable:
$
  & #pdeadforms($cal(D)$, $Delta$, $Gamma$, $H$, $Omega$) ::=
    forall pi_b thin ell thin alpha_0 thin tau_(p,0) thin tau_p thin w. thin
    #jread($Omega_H$, $pi_b$, $#avmb($ell$, $alpha_0$, $emptyset$, $tau_(p,0)$, $tau_p$, $w$)$) \
  & quad and (pi_b "lies in a named binding of the current frame of" Omega_H
    or pi_b "lies in a binding pushed for" H) \
  & quad and pi_b "does not lie inside a folded value of" Omega_H "hiding" alpha_0
    "or a lifetime of" #pchain($Omega_H$, $alpha_0$) \
  & quad arrow.r.double forall Gamma'. thin #jlftctxweak($Gamma$, $Gamma'$)
    and #pendable($cal(D)$, $#tobc($Delta$)$, $Gamma'$, $#tobc($Omega$)$)
    and (forall v in H. thin #pendable($cal(D)$, $#tobc($Delta$)$, $Gamma'$, $#tobc($v$)$)) \
  & quad quad arrow.r.double #phas_type($cal(D)$, $Delta$, $#lhext($Gamma'$, $Omega_H$)$, $emptyset$, $w$, $tau_p$)
$
A dead mutable borrow in another anonymous binding of the current frame keeps its give-back typing (it follows from
the forgettability of the anonymous bindings and $#pvarfrozen($Gamma$, $Omega$)$):
$
  & #pdeadformsanon($cal(D)$, $Delta$, $Gamma$, $H$, $Omega$) ::=
    forall pi_b thin ell thin alpha_0 thin tau_(p,0) thin tau_p thin w. thin
    #jread($Omega_H$, $pi_b$, $#avmb($ell$, $alpha_0$, $emptyset$, $tau_(p,0)$, $tau_p$, $w$)$) \
  & quad and pi_b "lies in an anonymous binding of the current frame of" Omega \
  & quad and pi_b "does not lie inside a folded value of" Omega_H "hiding" alpha_0
    "or a lifetime of" #pchain($Omega_H$, $alpha_0$) \
  & quad arrow.r.double #phas_type($cal(D)$, $Delta$, $#lhext($Gamma$, $Omega_H$)$, $emptyset$, $w$, $tau_p$)
$
Outside the current frame, a dead mutable borrow has its give-back typing, or an initial lifetime that cannot die
or lose protection in the callee:
$
  & #pdeadformsouter($cal(D)$, $Delta$, $Gamma$, $Omega$) ::=
    forall pi_b thin ell thin alpha_0 thin tau_(p,0) thin tau_p thin w. thin
    #jread($Omega$, $pi_b$, $#avmb($ell$, $alpha_0$, $emptyset$, $tau_(p,0)$, $tau_p$, $w$)$) \
  & quad and pi_b "does not lie inside a folded value of" Omega "hiding" alpha_0
    "or a lifetime of" #pchain($Omega$, $alpha_0$)
    and pi_b "lies outside the current frame" \
  & quad arrow.r.double #phas_type($cal(D)$, $Delta$, $#lhext($Gamma$, $Omega$)$, $emptyset$, $w$, $tau_p$)
    or alpha_0 in Gamma.#kw("frozen") union #pfrz($Gamma$, $Omega$)
$
Its restriction to the paths that are not visible is stored in two conjuncts: when the initial
lifetime $alpha_0$ is hidden, protected and neither frozen nor frozen-reached (and the path does not
lie inside a folded value hiding $alpha_0$ or a lifetime of its anchor chain), a dead borrow keeps
its give-back typing and a live one keeps its kill-step at $alpha_0$; and when the current lifetime
$alpha != alpha_0$ is hidden, protected and not frozen-reached (even if $alpha_0$ is not hidden or is
frozen-reached, when $alpha <= alpha_0$ holds through an upward hidden constraint), the borrow keeps
its kill-step at $alpha$:
$
  & #pouterprotforms($cal(D)$, $Delta$, $Gamma$, $Omega$) ::= \
  & quad (forall pi_b thin ell thin alpha_0 thin alpha^? thin tau_(p,0) thin tau_p thin w. thin
    #jread($Omega$, $pi_b$, $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $w$)$) \
  & quad quad and pi_b "does not lie inside a folded value of" Omega "hiding" alpha_0
    "or a lifetime of" #pchain($Omega$, $alpha_0$)
    and pi_b "lies outside the current frame" \
  & quad quad and pi_b "is not visible in" Omega
    and alpha_0 in {#phidden($Omega$)} and alpha_0 in #pprot($Gamma$, $Omega$)
    and alpha_0 in.not Gamma.#kw("frozen") union #pfrz($Gamma$, $Omega$) \
  & quad quad arrow.r.double (alpha^? = emptyset arrow.r.double
      #phas_type($cal(D)$, $Delta$, $#lhext($Gamma$, $Omega$)$, $emptyset$, $w$, $tau_p$)) \
  & quad quad quad and (alpha^? != emptyset arrow.r.double
      #phas_type($cal(D)$, $Delta$, $#lkill($#lhext($Gamma$, $Omega$)$, $alpha_0$)$, $emptyset$, $w$, $tau_p$))) \
  & quad and (forall pi_b thin ell thin alpha_0 thin alpha thin tau_(p,0) thin tau_p thin w. thin
    #jread($Omega$, $pi_b$, $#avmb($ell$, $alpha_0$, $alpha$, $tau_(p,0)$, $tau_p$, $w$)$) \
  & quad quad and pi_b "lies outside the current frame"
    and pi_b "is not visible in" Omega \
  & quad quad and alpha in {#phidden($Omega$)} and alpha in #pprot($Gamma$, $Omega$)
    and alpha in.not #pfrz($Gamma$, $Omega$) and alpha != alpha_0 \
  & quad quad arrow.r.double
    #phas_type($cal(D)$, $Delta$, $#lkill($#lhext($Gamma$, $Omega$)$, $alpha$)$, $emptyset$, $w$, $tau_p$))
$
The second conjunct is not implied by the first: the content may be typed at its promise only once the hidden
lifetimes between $alpha$ and $alpha_0$ are killed, and $alpha_0$ need not be hidden when $alpha <= alpha_0$
comes from $#eup($Omega$)$. At call entry, both conjuncts hold vacuously
(every protected lifetime is frozen-reached in $#lfreezeall($Gamma$)$:
$#pfrz($#lfreezeall($Gamma$)$, $Omega$) = #pprot($Gamma$, $Omega$)$); the second conjunct is created
at Reorg-Unfold from $#pfksviewhid($cal(D)$, $Delta$, $Gamma$, $Omega$)$ (a revealed chain root makes
an unprotected view protected again, or an anchored fold hiding its chain lies below a $bot$) and at
Reorg-Forget-MutableBorrow from the second conjunct of $#pfrozenkillsteps($cal(D)$, $Delta$, $Gamma$, $Omega$)$
(a newly hidden current lifetime anchored at the forgotten borrow), and every other step either moves it
or rewrites the content of such a borrow with a typing transfer in every killed context.
A dead mutable borrow of a named binding that lacks its give-back typing, not inside a folded value hiding its
initial lifetime or a lifetime of its anchor chain, has its initial lifetime frozen or frozen-reached outside the
current frame, and visible or protected inside it (it follows from the well-formedness of $Omega$,
$#phiddenpinned($Gamma$, $Omega$)$, $#pvarfrozen($Gamma$, $Omega$)$, $#pdeadformsouter($cal(D)$, $Delta$, $Gamma$, $Omega$)$
and $#ppinneddeadforms($cal(D)$, $Delta$, $Gamma$, $Omega$)$):
$
  & #punfitfrozen($cal(D)$, $Delta$, $Gamma$, $Omega$) ::=
    forall pi_b thin ell thin alpha_0 thin tau_(p,0) thin tau_p thin w. thin
    #jread($Omega$, $pi_b$, $#avmb($ell$, $alpha_0$, $emptyset$, $tau_(p,0)$, $tau_p$, $w$)$)
    and not #phas_type($cal(D)$, $Delta$, $#lhext($Gamma$, $Omega$)$, $emptyset$, $w$, $tau_p$) \
  & quad and pi_b "does not lie inside a folded value of" Omega "hiding" alpha_0
    "or a lifetime of" #pchain($Omega$, $alpha_0$)
    and pi_b "lies in a named binding" \
  & quad arrow.r.double (pi_b "lies outside the current frame" arrow.r.double
    alpha_0 in Gamma.#kw("frozen") union #pfrz($Gamma$, $Omega$)) \
  & quad quad and (pi_b "lies in the current frame" arrow.r.double
    alpha_0 in.not {#phidden($Omega$)} or alpha_0 in #pprot($Gamma$, $Omega$))
$
A dead mutable borrow inside the content of a pinned or cyclic mutable borrow, whose initial lifetime is hidden
and not protected, has its give-back typing:
$
  & #ppinneddeadforms($cal(D)$, $Delta$, $Gamma$, $Omega$) ::=
    forall pi_b thin ell thin alpha_0 thin tau_(p,0) thin tau_p thin w. thin
    #jread($Omega$, $pi_b$, $#avmb($ell$, $alpha_0$, $emptyset$, $tau_(p,0)$, $tau_p$, $w$)$) \
  & quad and pi_b "enters the content of a pinned or cyclic mutable borrow"
    and alpha_0 in {#phidden($Omega$)} without #pprot($Gamma$, $Omega$) \
  & quad and pi_b "does not lie inside a folded value of" Omega "hiding" alpha_0
    "or a lifetime of" #pchain($Omega$, $alpha_0$) \
  & quad arrow.r.double #phas_type($cal(D)$, $Delta$, $#lhext($Gamma$, $Omega$)$, $emptyset$, $w$, $tau_p$)
$

*Frozen kill-steps:* a mutable borrow at a path that is not visible, whose initial lifetime is
hidden and not protected, or lies outside the current frame and is neither frozen nor hidden, keeps its kill-step; a dead one keeps
it with its initial lifetime live, so that it can be pinned before it becomes visible, and so does
a live one that becomes visible when a folded value not hiding $alpha_0$ is unfolded (a strict
prefix of $pi_b$, visible in $Omega$ up to folded values, reads a value
$#avadt($Tau$, $n$, $#llfalse$, $(#ov($alpha^?$), theta_0)^?$, $#ov($tau$)$, $#ov($upsilon_k$)$, $#ov($eta$)$, $zeta^?$, $phi$)$
with $alpha_0 in.not {#ov($eta$)}$ and the rest of $pi_b$ is a field $k$ followed by a visible
position of $upsilon_k$), since BC sees it as dead, and a live one with a hidden initial lifetime
at a revealable path, which BC may also expose by activating an ARB. One
that lies inside a folded value hiding $alpha_0$ (a strict prefix of $pi_b$ reads a value
$#avadt($Tau$, $n$, $#llfalse$, $(#ov($alpha^?$), theta_0)^?$, $#ov($tau$)$, $#ov($upsilon$)$, $#ov($eta$)$, $zeta^?$, $phi$)$
with $alpha_0$ or a lifetime of $#pchain($Omega$, $alpha_0$)$ in ${#ov($eta$)}$) is exempt, as BC may fold it with a current that does not satisfy
its promise. A live one outside the current frame whose initial and current lifetimes are not hidden and whose
current lifetime $alpha$ or initial lifetime is not frozen keeps its kill-step at $alpha$, and so does one whose
initial lifetime is hidden, $alpha$ being neither hidden nor frozen, whether or not $alpha_0$ stays
protected when $alpha$ is killed:
$
  & #pfrozenkillsteps($cal(D)$, $Delta$, $Gamma$, $Omega$) ::=
    (forall pi_b thin ell thin alpha_0 thin alpha^? thin tau_(p,0) thin tau_p thin w. \
  & quad #jread($Omega$, $pi_b$, $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $w$)$)
    and pi_b "is not visible in" Omega \
  & quad and (alpha_0 in {#phidden($Omega$)} without #pprot($Gamma$, $Omega$)
    or (pi_b "lies outside the current frame" and alpha_0 in.not Gamma.#kw("frozen") union {#phidden($Omega$)})) \
  & quad and pi_b "does not lie inside a folded value of" Omega "hiding" alpha_0
    "or a lifetime of" #pchain($Omega$, $alpha_0$) \
  & quad arrow.r.double
    ((alpha^? = emptyset or pi_b "is visible in a folded value of" Omega
      "whose path is visible in" Omega "up to folded values and which does not hide" alpha_0 \
  & quad quad quad or (alpha_0 in {#phidden($Omega$)} and pi_b "is revealable in" Omega)) \
  & quad quad quad arrow.r.double #phas_type($cal(D)$, $Delta$, $#lhext($Gamma$, $Omega$)$, $emptyset$, $w$, $tau_p$)) \
  & quad quad and (alpha^? != emptyset arrow.r.double #phas_type($cal(D)$, $Delta$, $#lkill($#lhext($Gamma$, $Omega$)$, $alpha_0$)$, $emptyset$, $w$, $tau_p$))) \
  & and (forall pi_b thin ell thin alpha_0 thin alpha thin tau_(p,0) thin tau_p thin w. \
  & quad #jread($Omega$, $pi_b$, $#avmb($ell$, $alpha_0$, $alpha$, $tau_(p,0)$, $tau_p$, $w$)$)
    and pi_b "is not visible in" Omega and pi_b "lies outside the current frame" \
  & quad and (alpha_0 in.not {#phidden($Omega$)} and alpha in.not {#phidden($Omega$)}
    and (alpha in.not Gamma.#kw("frozen") or alpha_0 in.not Gamma.#kw("frozen")) \
  & quad quad or alpha_0 in {#phidden($Omega$)}
    and alpha in.not {#phidden($Omega$)} union Gamma.#kw("frozen")) \
  & quad arrow.r.double #phas_type($cal(D)$, $Delta$, $#lkill($#lhext($Gamma$, $Omega$)$, $alpha$)$, $emptyset$, $w$, $tau_p$))
$

*View kill-steps:* a live mutable borrow at a path that is not visible, whose current lifetime
$alpha != alpha_0$ is another lifetime, keeps its kill-step at $alpha$ whenever either $alpha_0$ is
hidden and not protected (and the path does not lie inside a folded value hiding $alpha_0$ or a
lifetime of $#pchain($Omega$, $alpha_0$)$), or $alpha$ is hidden and not protected (and the path does
not lie inside a folded value hiding $alpha$ or a lifetime of $#pchain($Omega$, $alpha$)$). BC never
sees such a borrow, so nothing else checks its content against its promise once $alpha$ dies:
$
  & #pfksviewhid($cal(D)$, $Delta$, $Gamma$, $Omega$) ::=
    forall pi_b thin ell thin alpha_0 thin alpha thin tau_(p,0) thin tau_p thin w. \
  & quad #jread($Omega$, $pi_b$, $#avmb($ell$, $alpha_0$, $alpha$, $tau_(p,0)$, $tau_p$, $w$)$)
    and pi_b "is not visible in" Omega and alpha != alpha_0 \
  & quad and ((alpha_0 in {#phidden($Omega$)} without #pprot($Gamma$, $Omega$)
      and pi_b "does not lie inside a folded value of" Omega "hiding" alpha_0
        "or a lifetime of" #pchain($Omega$, $alpha_0$)) \
  & quad quad or (alpha in {#phidden($Omega$)} without #pprot($Gamma$, $Omega$)
      and pi_b "does not lie inside a folded value of" Omega "hiding" alpha
        "or a lifetime of" #pchain($Omega$, $alpha$))) \
  & quad arrow.r.double #phas_type($cal(D)$, $Delta$, $#lkill($#lhext($Gamma$, $Omega$)$, $alpha$)$, $emptyset$, $w$, $tau_p$)
$
The clause has no frame premise: it is moved along every context change that does not enlarge
$#pprot($Gamma$, $Omega$)$, at call entry and at return in particular. It supplies the second conjunct
of $#pouterprotforms($cal(D)$, $Delta$, $Gamma$, $Omega$)$ when an unfold makes an unprotected hidden
view protected again, and supplies the second conjunct of $#pfrozenkillsteps($cal(D)$, $Delta$, $Gamma$, $Omega$)$
when an unfold reveals an unprotected hidden view.
$#phiddenpinned($Gamma$, $Omega$)$, $#ppinnedlinks($cal(D)$, $Delta$, $Gamma$, $Omega$)$,
$#pfrozenkillsteps($cal(D)$, $Delta$, $Gamma$, $Omega$)$,
$#pfksviewhid($cal(D)$, $Delta$, $Gamma$, $Omega$)$ and
$#pouterprotforms($cal(D)$, $Delta$, $Gamma$, $Omega$)$ are
conjuncts of the simulation invariant;
$#pdeadforms($cal(D)$, $Delta$, $Gamma$, $H$, $Omega$)$,
$#ppinneddeadforms($cal(D)$, $Delta$, $Gamma$, $Omega$)$,
$#pdeadformsouter($cal(D)$, $Delta$, $Gamma$, $Omega$)$,
$#pdeadformsanon($cal(D)$, $Delta$, $Gamma$, $H$, $Omega$)$ and $#punfitfrozen($cal(D)$, $Delta$, $Gamma$, $Omega$)$
are derived from it. $#pdeadforms($cal(D)$, $Delta$, $Gamma$, $H$, $Omega$)$ follows from the well-formedness of
$Omega_H$, $#phiddenwf($Gamma$, $Omega_H$)$ (with its third conjunct over the held values) and
$#pvarfrozen($Gamma$, $Omega_H$)$. $#ppinneddeadforms($cal(D)$, $Delta$, $Gamma$, $Omega$)$ follows from
$#pfrozenkillsteps($cal(D)$, $Delta$, $Gamma$, $Omega$)$ alone: a path entering the content of a pinned or
cyclic mutable borrow is not visible. $#pdeadformsouter($cal(D)$, $Delta$, $Gamma$, $Omega$)$ follows from
$#pfrozenkillsteps($cal(D)$, $Delta$, $Gamma$, $Omega$)$, $#pouterfrozen($Gamma$, $Omega$)$ and
$#pouterprotforms($cal(D)$, $Delta$, $Gamma$, $Omega$)$.

*Pinned contents:* the content of a pinned mutable borrow whose initial lifetime is live has dead
fold anchors:
$
  & #ppmbanchorshidden($Gamma$, $Omega$) ::=
    forall pi thin ell thin alpha_0 thin beta^? thin tau_(p,0) thin tau_p thin tau_c thin v_c. thin
    #jread($Omega$, $pi$, $#avpmb($ell$, $alpha_0$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_c$, $v_c$)$) \
  & quad and not (#lhext($Gamma$, $Omega$) tack.r #ldead($alpha_0$))
    arrow.r.double #panchorsdead($#lhext($Gamma$, $Omega$)$, $v_c$)
$

*Forget folds:* an ADT value made by Reorg-Forget-MutableBorrow ($phi = #lltrue$) hides a lifetime:
$
  #pphifoldexists($Omega$) ::= forall pi thin Tau thin n thin #kw("cons") thin h thin #ov($tau$) thin #ov($upsilon$) thin #ov($eta$) thin zeta^?. thin
    #jread($Omega$, $pi$, $#avadt($Tau$, $n$, $#kw("cons")$, $h$, $#ov($tau$)$, $#ov($upsilon$)$, $#ov($eta$)$, $zeta^?$, $#lltrue$)$)
    arrow.r.double #ov($eta$) != []
$
$#ppmbanchorshidden($Gamma$, $Omega$)$ and $#pphifoldexists($Omega$)$ are conjuncts of the simulation
invariant.

*Outer revealed lifetimes:* a callee may reveal a lifetime that its caller hides, which BC then
sees in the caller's memory only below a forgettable bottom. Let
$#phardlfts($v$)$ be the initial lifetimes whose liveness Reorg-EndLifetimes asks of the node $v$:
${alpha_0}$ for an ML and a VML, ${alpha_0, beta_0}$ for an RB and for an RL with $#kw("res") = #lltrue$,
${beta_0}$ for an RL with $#kw("res") = #llfalse$, a CRL and a CRB, and $emptyset$ otherwise. A
path _crosses no forgettability source_ when it enters no content of a bottom, of a dead borrow, of a VML, of a CRL
or of a reserved loan with $#kw("res") = #llfalse$. Below a pinned or cyclic mutable borrow, an
activated reserved loan or borrow, or a folded ADT value at a visible path outside the current frame, a node with a hard initial lifetime
neither frozen nor hidden has an ancestor-or-self below the container whose BC view is forgettable:
$
  & #pouterrevealed($cal(D)$, $Delta$, $Gamma$, $Omega$) ::=
    forall pi_y thin y thin e thin pi thin u. \
  & quad #jread($Omega$, $pi_y$, $y$) and pi_y "is visible in" Omega "and lies outside the current frame"
    and y in {#kw("PMB"), #kw("CMB"), #kw("ARL"), #kw("ARB"), "folded ADT value"} \
  & quad and #jread($Omega$, $pi_y pconcat [e] pconcat pi$, $u$)
    and pi_y pconcat [e] pconcat pi "crosses no forgettability source" and u "is not an MB" \
  & quad and (exists a in #phardlfts($u$). thin a in.not Gamma.#kw("frozen") union {#phidden($Omega$)}) \
  & quad arrow.r.double exists pi_1 thin pi_2 thin w thin Alpha thin #kw("inside"). thin
    pi = pi_1 pconcat pi_2 and #jread($Omega$, $pi_y pconcat [e] pconcat pi_1$, $w$) \
  & quad quad and #jforgetbc($cal(D)$, $#tobc($Delta$)$, $#lhext($Gamma$, $Omega$)$, $Alpha$, $#kw("inside")$, $#tobc($w$)$)
$
It is a conjunct of the simulation invariant.

*Promise-landed borrows and landed loans:* a _folded spine_ of a value $v$ is a path that enters only boxes,
MBs, tuples, ADT values, sets of variants (their field values), conditional values and the contents of FMLs,
SLs, RLs with $#kw("res") = #lltrue$, ARLs and ARBs. A node _holds a live reservation_ when it is an RL with $#kw("res") = #lltrue$ (a _live reservation_),
or an SL, an FML or a conditional value whose content holds one. A _typing anchor_ of $v$ is a path $Q$ whose
node $w$ is typed by a type $tau$ that BC does not see: the
declared type of a field of a folded ADT value at a folded spine, the type $#tmutb($beta^?$, $tau_f$, $tau_p$)$ of the content of an
$#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)$ at a folded spine, or the future type $tau_f$ of an ARL at a folded spine, typing the content of the loan the ARL
holds when a folded spine enters that loan and it holds no live reservation.
$#pstructatd($cal(D)$, $l$, $w$, $tau$, $P$, $tau'$)$ walks $tau$ along $w$ to $tau'$ at $P$: through
boxes, MBs (by their current type), tuples, constructed and folded ADT values (by the field types their typing
assigns), conditional values (by the branch they hold), loan nodes other than live reservations (if
$l = #llfalse$, only those a folded spine enters), type-level loans of no lifetime (at any node) and, if
$l = #lltrue$: type-level loans; a $bot$ type (everything below it is $bot$); a reserved-loan type, by its
future type at a node that holds no live reservation, and by its
current type into the content of a live reservation; a reserved-borrow type at an MB, by its current type into the MB's content;
the field $k$ of a constructed ADT value of constructor $n$ at a set-of-variants type
$#tvariants($Tau$, $#ov($tau$)$, $#vlookup($V$, $m$)$)$ with $#vlookup($V$, $n$) = #psome($#ov($mu$)$)$, by
$mu_k$; the field $k$ of a set of variants
#avvariants($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon$)$, $V$), by the type of the field $k$ of its
actual constructor in a set-of-variants type ($mu_k$ when $#vlookup($V'$, $n$) = #psome($#ov($mu$)$)$), a
constructor type of $C_n$ (its field type $k$) or an ADT type (the field type $k$ of the constructor $n$);
and the conditional type of any value when both branches reach some $bot$ (the walk ends at the first branch's).
This last step walks both branches of the type along the same value and the same path, the branch a
conditional value holds included, and it is taken at conditional values too. Since the conditional
values of the environment on one symbolic identifier hold the same branch (the conditional agreement,
a conjunct of the simulation invariant, @sec-llbca-bc-sim), a $bot$ it reaches is one of the branch the flags select. It is allowed at conditional
values so that the walk is kept when a shared loan node is removed (the drop of the dead hidden
shared loans at the end of the End phase): a step taken at the removed node is then taken at the
node below it, a conditional value included; the walk is the least one containing the other steps and
closed under these removals. A path $P$ of $v$ is _below_ $bot$, $#pbelowbot($cal(D)$, $v$, $P$)$, when
$P = Q pconcat P_1 pconcat P_2$ for an anchor $Q$ with $#pstructatd($cal(D)$, $#lltrue$, $w$, $tau$, $P_1$,
$#tbot($A$)$)$. An MB at $S$ of $v$ is _exposed_ when $S$ is a folded spine of $v$, not below $bot$, and enters
no content of an ARL or an ARB. The promise $tau_p$ of an MB with content $w$ _covers_ a path $X$ of $w$,
$#ppromisecovers($cal(D)$, $w$, $tau_p$, $X$)$, when $X = X_1 pconcat X_2$ with
$#pstructatd($cal(D)$, $#lltrue$, $w$, $tau_p$, $X_1$, $#tbot($A$)$)$. A _landing subject_ of initial lifetime
$alpha_0$ at $P$ of $v$ is an ML or a VML of initial lifetime $alpha_0$, a live reservation of initial lifetime or
initial future lifetime $alpha_0$, an RL with $#kw("res") = #llfalse$ of initial lifetime $alpha_0$, or a CRL
of initial future lifetime $alpha_0$, read at $P$ in $v$:
$
  & #ppromiselanded($cal(D)$, $Gamma$, $Omega$) ::= forall (#ebinding($x$, $v$)) in #ebindings($Omega$) thin S
    thin X. thin #jread($v$, $S$, $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $w$)$)
    and "the MB at" S "is exposed" \
  & quad and (alpha_0 in #phidden($Omega$) or alpha^? in #phidden($Omega$) or
    ((#ebinding($x$, $v$)) "outside the current frame" \
  & quad quad and (alpha_0 in Gamma.#kw("live") without Gamma.#kw("frozen") or
    alpha^? in Gamma.#kw("live") without Gamma.#kw("frozen")))) \
  & quad and w "has a landing subject of initial lifetime" a "at" X
    "with" (a in #phidden($Omega$) or ((#ebinding($x$, $v$)) "outside the current frame" and
    a in.not Gamma.#kw("frozen"))) \
  & quad arrow.r.double #ppromisecovers($cal(D)$, $w$, $tau_p$, $X$) or X "is not a folded spine of" w
    or #pbelowbot($cal(D)$, $w$, $X$) or X "enters the content of an ARL or an ARB of" w \
  & quad quad or S pconcat [pderef] pconcat X "lies inside a folded value of" v "hiding" a
    "or a lifetime of" #pchain($Omega$, $a$) \
  & quad quad or ((#ebinding($x$, $v$)) "in the current frame" and
    #phidbelow($cal(D)$, $#lhext($Gamma$, $Omega$)$, $v$, $S pconcat [pderef] pconcat X$)) \
  & #ploanslanded($cal(D)$, $Gamma$, $Omega$) ::= forall (#ebinding($x$, $v$)) in #ebindings($Omega$) thin P.
    thin v "has a landing subject of initial lifetime" alpha_0 "at" P \
  & quad and (alpha_0 in #phidden($Omega$) or ((#ebinding($x$, $v$)) "outside the current frame" and
    alpha_0 in.not Gamma.#kw("frozen"))) \
  & quad arrow.r.double P "is not a folded spine" or #pbelowbot($cal(D)$, $v$, $P$) or
    P "enters the content of an ARL or an ARB" \
  & quad quad or P "lies inside a folded value of" v "hiding" alpha_0
    "or a lifetime of" #pchain($Omega$, $alpha_0$) \
  & quad quad or ((#ebinding($x$, $v$)) "in the current frame" and
    #phidbelow($cal(D)$, $#lhext($Gamma$, $Omega$)$, $v$, $P$))
$
They are conjuncts of the simulation invariant. The disjunct "lies inside a folded value" covers the loans a fold hides: the existential
of a folded value types the loan of its own hidden lifetime, with no $bot$. In $#ppromiselanded($cal(D)$, $Gamma$,
$Omega$)$ the other disjuncts are read within the content $w$: a $bot$ that an anchor above the MB places
above the subject does not land it.

_Unexposed outer borrows._ The _member_ lifetimes of $(Gamma, Omega)$ are the live or protected ones that
are neither frozen nor reached from a frozen one along the fold anchors:
$#pmemlfts($Gamma$, $Omega$) = (Gamma.#kw("live") union #pprot($Gamma$, $Omega$)) without
(Gamma.#kw("frozen") union #pfrz($Gamma$, $Omega$))$. They are the lifetimes the current frame may still
end or reveal. The conjunct $#kw("outer_unexposed")$ asks that no exposed MB of a named binding outside the
current frame carries one, as its initial lifetime or as its view:
$
  & #pouterunexposed($cal(D)$, $Gamma$, $Omega$) ::= forall (#ebinding($x$, $v$)) in #ebindings($#eoutframes($Omega$)$) thin S.
    thin #jread($v$, $S$, $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $w$)$) \
  & quad and (alpha_0 in #pmemlfts($Gamma$, $Omega$) or alpha^? in #pmemlfts($Gamma$, $Omega$))
    arrow.r.double "the MB at" S "is not exposed"
$
It is the continuation of $#pouterfrozen($Gamma$, $Omega$)$ into the folded values of the outer frames,
where the BC view stops at the header: an MB of an outer binding that BC sees has frozen lifetimes, and one
that BC does not see but that lies on a folded spine, not below $bot$ and out of activated content (the
positions a wrap of the walk or of the fold pass crosses) carries no lifetime of the current frame either,
unless a fold hiding it is anchored at a frozen lifetime (a hidden lifetime is not frozen, so a
frozen-reached one is not a member). As $#pouteranchor($Gamma$, $Omega$)$, it is stored, and it has a
per-depth carry across a function body (_Caller frames_, @sec-llbca-bc-sim) of which it is the instance at
the top level. It is vacuous at the entry of a function body (the caller's live lifetimes are frozen
there) and in an environment with one frame. The exactness of the walk's raise is what it rules out: a
chain raise of the walk to exactly the header the enclosing field type assigns could un-bury an MB of a
caller frame, so the walk raises only to a header between the old one and that one, keeping every landing
walk of the raised value.

_Syntactic landing of the outer subjects._ The conjunct $#kw("outer_nf_syn")$ asks that, in the frames
below the current one, a subject whose lifetime is not frozen be landed _syntactically_, by the hiding
disjunct of $#ploanslanded($cal(D)$, $Gamma$, $Omega$)$ (activated content is no exemption). The subjects of a lifetime $a$ are the landing subjects of initial lifetime $a$ (when
$a in.not Gamma.#kw("frozen")$) and the reserved borrows
$"RB"("res", ell, a, alpha, tau_p, overline(tau), beta_0, beta, tau_f_0, tau_f)$ whose future
initial lifetime $beta_0$ is not $a$ (when $a in.not Gamma.#kw("frozen") union #pfrz($Gamma$, $Omega$)$):
$
  & #pouternfsyn($Gamma$, $Omega$) ::= forall (#ebinding($x$, $v$)) in #ebindings($#eoutframes($Omega$)$) thin P. \
  & quad ((v "has a landing subject of initial lifetime" a "at" P and a in.not Gamma.#kw("frozen")) \
  & quad quad or (v "has an RB of initial lifetimes" (a, beta_0) "at" P "with" beta_0 != a
    "and" a in.not Gamma.#kw("frozen") union #pfrz($Gamma$, $Omega$))) \
  & quad arrow.r.double P "is not a folded spine" \
  & quad quad or P "lies inside a folded value of" v "hiding" a "or a lifetime of" #pchain($Omega$, $a$)
$
Its lifetimes are the hidden ones and the live ones that are not frozen: those the current frame may still
reveal or end. A subject that only a $bot$ lands (deep below $bot$, through the reserved-loan or
mutable-loan type of a header) is the one whose landing an arrival can uncover: when the lifetime ends in
a callee, the End gives a value back at the subject's slot, and a reservation in that value can make the
walk that reached the $bot$ stop above it. Under $#kw("outer_nf_syn")$ every such slot is _safe_ (off the
spine, or, the lifetime being neither frozen nor hidden, impossible), which is what the End reads at its
entry. It also gives the End's _promise-slot_ fact: a give-back slot (a loan of a dying lifetime, which is
neither frozen nor hidden, or a cyclic mutable loan, off the spine by the closed cycles) inside the content
of an exposed MB of an outer binding would lie on the binding's folded spine (the exposed MB is on it, and
the slot on its content's spine), so the clause rules every such slot out and no promise has to cover it. Its current-frame twin is the target of _REAL_ (below), in the form that enters activated
content: before a call, no hidden subject of the current frame on a folded spine, in activated content
or not, has a _fold drop_ on its path (a folded field whose view reflects the hidden lifetime along the
spine while its declared field type does not and passes a hiding shape there, as `resAct` at a live
reservation) or an _activated drop_ (the same inside the content of an activated reserved loan or
borrow). _REAL_ removes every such drop by the steps of its descent (the de-reservation at a live
header, the header retarget at a nested fold, Dead-Right-F, the $bot$ row, the lift of an activated
content), so at the call the caller's current-frame loan subjects of the lifetimes not frozen in the
callee, which are hidden, are landed syntactically (off the spine or chain-landed, activated content
included) when they move below the callee's frame. It is stored. Its transports are proved for the steps of a statement (they keep the frames below
the current one, or write a binding of any frame by a leaf no folded spine leaves, a same-shape
rewrite, a spine-fixed rewrite or a shared-loan insertion), for the hides, the reveal's unfold (a chain
member still hidden stays one: no anchor-pair target is hidden by the unanchored fold the unfold
reveals), the substitutions, the symbolic expansion, the layout restore, the fold-pass steps, the
pop and the End. Along the End run both syntactic clauses are carried in a _run form_ with their chains
read in the End's entry environment: a subject is off the spine, chain-landed, or _pending_ (at or below
an MB whose initial lifetime is dying, i.e. not live in the End's context), together with a companion
fact on the soft slots (the cyclic mutable loans, cyclic reserved borrows and reserved borrows with
$"res" = "false"$ of the outer bindings are off the spine or pending; at the entry by the closed cycles
and validity). Every give-back of the End run writes its content at a slot that no arrival can expose (a
loan of a dying lifetime, which is neither frozen nor hidden, or a soft slot), an activation of a
reserved borrow at $"res" = "true"$ writes an ARB whose MB has the borrow's future initial lifetime (if
it is the dying one, everything below it is pending; otherwise the borrow was a subject of its dying
initial lifetime, so its slot was free), the other rules are leaves or same-shape rewrites (a write
through an MB keeps its header, so pending stays pending). At the run's end no MB of a dying initial
lifetime is left ($#kw("noLifetimeFor")$), so the pending disjunct is empty and the run form is the
clause. The metadata End and the dead-hidden cleanup keep the two disjuncts; the post-phase walk's steps
are current-frame steps or DEAD-RIGHT-F (a dead borrow, no subject and no spine below it); the exit pass
writes leaves, same-shape rewrites, de-reservations at the same path and, for WRAP-V, a current-frame
VML (under $#kw("outer_mb_syn")$ at the pass's state a WRAP-V target is in the current frame). At the program's start the clause holds vacuously (the initial
environment has a single frame); at the return the caller's clause is carried along the body (below).
At the call entry the frames below the caller's current one keep the caller's clause (the freeze only
grows the frozen lifetimes, the push only grows the anchor chains). The caller's current frame's loan
subjects of the lifetimes not frozen in the callee (hidden ones, by validity) are landed syntactically by
the caller's _readiness_ ($#kw("call_ready")$: a hidden, non-frozen landing subject of a named binding of the
current frame is off the folded spine or chain-landed, with no exemption of activated content), which
holds at every call: the top-level statement step either finds it already holding together with the old
landing clauses, or runs _REAL_; the step of a callee body runs _REAL_ at every call; _REAL_'s target (no
fold drop and no activated drop of a hidden current-frame subject on a folded spine) gives it; it is carried through the argument operands (a move writes a $bot$ leaf and pushes
the value, a copy or a literal pushes a value hiding nothing, a pack keeps the hidden lifetimes and the
anchor pairs). The caller's current-frame reserved-borrow subjects at call entry have
$a in #phidden($Omega$) without #pprot($Gamma$, $Omega$)$ (as
$#pfrz($#lfreezeall($Gamma$)$, $Omega$) = #pprot($Gamma$, $Omega$)$) and $beta_0 != a$; by
$#phiddenpinned($Gamma$, $Omega$)$, $#phiddenwf($Gamma$, $Omega$)$, $#prbhiddeneq($Omega$)$ and
$#pupwf($Gamma$, $Omega$)$ neither $a$ nor $beta_0$ appears in $#tobc($v$)$ outside layout
annotations, so any such borrow on a folded spine has a fold drop or activated drop and is landed
by $#kw("call_ready")$ / _REAL_ alongside hidden loan subjects.

_Hidden reserved borrows._ The conjunct $#prbhiddeneq($Omega$)$ asks that a reserved borrow, at any path of
any binding (named or anonymous, in every frame, the held values included), whose future initial
lifetime $beta_0$ is hidden, have $alpha_0 = beta_0$:
$
  & #prbhiddeneq($Omega$) ::= forall pi. thin
    #jenvread($Omega$, $pi$, $"RB"("res", ell, alpha_0, alpha, tau_p, overline(tau), beta_0, beta, tau_f_0, tau_f)$) \
  & quad and beta_0 in #phidden($Omega$) arrow.r.double alpha_0 = beta_0
$
It is not a consequence of the other conjuncts: well-formedness alone allows two distinct hidden lifetimes
related through anchor pairs. It is an inductive fact of the simulation's states, stored and supplied by
every producer of the invariant by a theorem: the only creation of a reserved borrow (Rv-ReservedBorrow)
gives it two live, hence visible, initial lifetimes; the only steps that hide a lifetime (Reorg-Fold and
Reorg-Forget-MB) keep every reserved borrow, and a reserved borrow whose future initial lifetime $beta_0$ they hide
had, by its well-formedness $alpha_0 <= beta_0$ in $#lhext($Gamma$, $Omega$)$ and its validity ($alpha_0$
live), $alpha_0 = beta_0$ (no nontrivial constraint of $Gamma$ and no upward hidden constraint of $#eup($Omega$)$ enters a newly hidden lifetime, so no other lifetime of $#lhext($Gamma$, $Omega$)$ is below $beta_0$); every renaming
(the unfold's, Reorg-RenameHidden, Reorg-SubstLifetimes, Reorg-CollapseLifetimes, the normalizations)
separates the hidden lifetimes; every other step keeps each reserved borrow's initial lifetimes and adds
no hidden lifetime (Reorg-Subtype and the refinements by the coupling of the reserved records, a copy holds
no reserved borrow, a move, a store or a pack relocates values, the End gives back values obtained by
subtyping, rewrites nodes in place or wraps them, and its metadata step keeps the reserved borrows'
initial lifetimes). Along the End the hidden lifetimes are kept, so the conjunct is carried for the
entry's hidden lifetimes across the End run, the metadata End, the closing drop, the post-phase walk and
the exit pass. At the program's start it holds vacuously (no lifetime is hidden).

_Syntactic burial of the outer borrows._ The conjunct $#kw("outer_mb_syn")$ is the borrow twin of
$#kw("outer_nf_syn")$: in the frames below the current one, a mutable borrow whose initial lifetime or
current view lifetime is neither frozen nor frozen-reached is buried _syntactically_:
$
  & #poutermbsyn($Gamma$, $Omega$) ::= forall (#ebinding($x$, $v$)) in #ebindings($#eoutframes($Omega$)$) thin P.
    thin v "has an MB of initial lifetime" alpha_0 "and view" alpha^? "at" P \
  & quad arrow.r.double (alpha_0 in.not Gamma.#kw("frozen") union #pfrz($Gamma$, $Omega$)
    arrow.r.double P "is not a folded spine" \
  & quad quad quad or P "lies inside a folded value of" v "hiding" alpha_0 "or a lifetime of" #pchain($Omega$, $alpha_0$)) \
  & quad quad and (alpha^? = alpha and alpha in.not Gamma.#kw("frozen") union #pfrz($Gamma$, $Omega$)
    arrow.r.double P "is not a folded spine" \
  & quad quad quad or P "lies inside a folded value of" v "hiding" alpha "or a lifetime of" #pchain($Omega$, $alpha$))
$
(round m402A: without the former exemption of activated content; an MB in the content of an ARL or ARB
of an outer frame on a spine is buried by a hiding fold or not at all).
It is $#kw("outer_unexposed")$ with the type-level burial (deep below $bot$) replaced by the value-level
one: a bad fold header (a header whose crossed borrow's current type is not below its promise) can make a
type-level burial lose a crossed borrow's typing when a write below it moves the view, a value-level one
cannot. At a call its class is empty in the frames the call makes outer (by $#phiddenpinned($Gamma$, $Omega$)$,
the caller's borrows on a spine outside a fold hiding their initial or view chain have a live or a hidden
protected initial and current view lifetime, which the freeze makes frozen or frozen-reached), and
$#pfrz($Gamma$, $Omega$)$ only grows in a callee; an arrival into an
outer frame lands below a slot $#kw("outer_nf_syn")$ puts off the spine, or (a reserved borrow's
activation of another lifetime) below a slot $#kw("outer_nf_syn")$ frees by its RB subject. Under it,
no exit-walk violator, no WRAP-V target and no write or ARL-LIFT step of the post-phase walk lies in an
outer frame. With the burial of the End's outer landing slots (every MB at or below
an outer landing slot is off the spine or in activated content) it refutes every trigger of the post-phase
walk at an outer binding, so the walk's write and ARL-LIFT steps are steps of the current frame, which keep
the frames below and so the caller kill-steps. It is stored, and supplied by every producer of the
invariant by a theorem (no temporary row reads it directly; but its End-run carry reads
$#kw("outer_nf_syn")$ at the End's entry, so it is exactly as established as that clause, whose call
entry reads $#prbhiddeneq($Omega$)$; at the program's start it holds vacuously, the
initial environment having a single frame): every statement step and reorganization (a write of the current frame keeps the
frames below and the anchor pairs, hence $#pfrz($Gamma$, $Omega$)$; a write in any frame of a leaf, a
dead or pinned borrow, $bot$ or a shared loan creates no MB on a spine; NORM and RAISE rewrite a node in
place, an MB keeping its initial lifetime; hides only grow the frozen-reached set; the plain unfold
removes an unanchored fold, which carries no anchor pair; substitutions map the frozen and frozen-reached
lifetimes into their images), the fold pass, the End exit's pass (every live step, every terminal wrap and
every pin of policy P writes no MB on a spine), and the call entry (by $#kw("hidden_pinned")$, the
freeze and validity, with no realization step). Its End-run carry is proved: from the End's entry, with its
gate ($alpha_0 in.not Gamma.#kw("frozen") union #pfrz($Gamma$, $Omega_0$)$) and its chain read at the entry,
in the run form with the pending disjunct (above), across the ending of the hard shared borrows, every
cleanup rule (leaves block the spine below them, a same-shape rewrite keeps a borrow's initial lifetime, a
give-back writes at a slot that $#kw("outer_nf_syn")$ or the soft-slot fact frees, an activation writes an
ARB whose content is pending or at a free slot), the run's end ($#kw("noLifetimeFor")$), the metadata
End, the drop of the dead hidden shared loans and every step of the post-phase walk (write, ARL-LIFT and AW
steps are steps of the current frame, DEAD-RIGHT-F writes a dead borrow); at a walk state the frozen set is
the entry's and $#pfrz$ and the chains have only grown. The burial of the landing slots is proved too, over
coordinates _faithful to the closing drop_: a landing slot's coordinates walk the End's entry value and the
walk-state value in step and skip a hidden shared loan of the entry only where the walk state has no hidden
shared loan of the same identifier there (with the uniqueness of loan identifiers this is exactly the drop's
choice; no step between the End's entry and the walk un-hides a hidden shared loan or creates one above an
untouched place, so an untouched binding has no landing slot). It follows from a _slot invariant_ carried
from the End's entry: at every such pair of places of an outer binding, the walk-state node keeps the entry
node's slot heads (and, before the drop, its hidden-loan identifier), or the place is off the spine or in
activated content, or the node is an activated reserved node — leaves and in-place rewrites keep the slot
heads, every give-back writes at a slot $#kw("outer_nf_syn")$ or the soft-slot fact puts off the spine, an
activation writes an ARB; the closing drop maps the pairs of the pre-drop value to those of the dropped
one; the walk's outer steps write dead borrows. At a landing slot the slot head is gone, so everything at
or below it is off the spine or in activated content. At the return, the caller's clause for the
lifetimes the callee froze or froze-reached (outside the callee's class) is carried along the body: every
statement step, reorganization and call carries both clauses $#kw("outer_mb_syn")$ and $#kw("outer_nf_syn")$
in the frames from depth 2 on, at every frozen set below the carry's family (the gate and chains read at
the step's own state); the entry pushes the callee's frame (the caller's frames from depth 1 on become the
body's from depth 2 on), and the return pops it, the pop keeping the anchor pairs. An End's walk and exit
pass carry them in every frame: under $#kw("outer_mb_syn")$ at the pass's state, WRAP-V writes in the
current frame. At the popped state the carried $#kw("outer_nf_syn")$ also gives the caller's _landing
gap_ (the outer-frame disjuncts of the landing and promise clauses for the lifetimes the callee froze and
the caller did not): such a subject is off the folded spine or chain-landed, and below an exposed MB off
the spine means off the content's spine.

The last disjunct (the _hiding shapes_) holds in the current frame only.
$#phidbelow($cal(D)$, $Gamma'$, $v$, $P$)$ holds when the type walk of the BC view $#tobc($v$)$ along
$P$ (through boxes, MBs and reserved borrows by their content type, tuples, constructed ADT types, folded
ADT types by their declared field types, conditional types by the branch $P$ takes, and type-level loans:
the walk enters a type-level mutable loan, or a reserved-loan type by its future type, in $Gamma'$ with
that loan's lifetime killed) passes a position whose type, in the context reached, is a _hiding shape_:
$bot$; an MB, an SB or (by its future lifetime) a reserved-borrow type of a dead lifetime; or, below a
reserved-loan type entered by its current type, a lifetime of the reservation that is dead
(`resGone`), a mutable-loan type activated by it (`resAct`), or a reserved-loan type of a dead lifetime
activated by it (`resDead`). BC does not see the subject below such a position (Subtype-MutableBorrow-Dead-Right,
the reserved-loan rules, Subtype-Bot), so no rule reads its landing there. In the current frame both clauses
follow from the well-formedness of the bindings, $#phiddenwf($Gamma$, $Omega$)$ and the outer-frame clause:
a hidden subject on a folded spine, outside activated content, is either reflected by its binding's view,
and then inside a folded value hiding it or a lifetime of its chain, or below a hiding shape. Before a call,
the derivation runs a reorganization of the current frame that keeps the BC view (_REAL_: the value-level
images of the shapes' rules, Subtype-MutableBorrow-Dead-Right, the de-reservation and Subtype-Bot) after
which no current-frame subject needs the last disjunct; the frames that become outer at the call then
satisfy the clauses without it. Outside the current frame the last disjunct is never used.

In the simulation proof, _REAL_ is the reorganization that precedes a call statement (`call` and
`callPtr`): a statement may start with a reorganization that keeps the context and the BC view (for a
`match` it is the reveal, for a call it is _REAL_). The current-frame clauses without the last
disjunct, which hold at its result, are then carried through the evaluation of the arguments, the held
argument values included, and through the fresh lifetime and the dropped function pointer of `callPtr`,
up to the push of the callee frame, where they become the outer-frame clauses of the callee. That _REAL_
exists (from the simulation invariant, a reorganization to a state satisfying the invariant and these
clauses, with the same BC view, hidden lifetimes, fold anchors and outer frames) is proved; its result
also has no fold drop of a hidden subject in the current frame (_Syntactic landing of the outer
subjects_, @sec-llbca-hidden).

*Frozen type-variable payloads:*
$
  #pvarfrozen($Gamma$, $Omega$) ::= forall b thin v thin pi thin a thin w. thin
    (#ebinding($b$, $v$)) in #ebindings($Omega$) and #jreadty($v$, $pi$, $#avvar($a$, $w$)$)
    arrow.r.double #pvaluefrozen($Gamma$, $w$)
$
It is a conjunct of the simulation invariant and, in the context $Gamma$ the phase starts from, of
the invariant of lifetime ending.

*During lifetime ending:* a give-back may expose the content of a bottom, whose fold anchors
are dead until the closing End of Reorg-EndLifetimes resets them:
$
  #panchorsdead($Gamma$, $#avadt($Tau$, $n$, $#kw("cons")$, $(#ov($alpha^?$), theta_0)^?$, $#ov($tau$)$, $#ov($upsilon_k$)$, $#ov($eta$)$, $zeta^?$, $phi$)$)
    &::= Gamma tack.r #ldead($zeta^?$) and forall k. thin #panchorsdead($Gamma$, $upsilon_k$) \
  #panchorsdead($Gamma$, $#avbot($v^?$, $tau$)$) &::= top
$
the other values requiring it of their child values.

*Contained fold anchors:* the fold anchors in the content of an MB, PMB, RL or VML are dead once its
initial lifetime is killed, and those in the content of a CMB or CRL are dead:
$
  #panchorscontained($Gamma$, $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v_c$)$)
    &::= #panchorsdead($#lkill($Gamma$, $alpha_0$)$, $v_c$) and #panchorscontained($Gamma$, $v_c$) \
  #panchorscontained($Gamma$, $#avpmb($ell$, $alpha_0$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_c$, $v_c$)$)
    &::= #panchorsdead($#lkill($Gamma$, $alpha_0$)$, $v_c$) and #panchorscontained($Gamma$, $v_c$) \
  #panchorscontained($Gamma$, $#avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
      $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$)
    &::= #panchorsdead($#lkill($Gamma$, $alpha_0$)$, $v_c$) and #panchorscontained($Gamma$, $v_c$) \
  #panchorscontained($Gamma$, $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$)
    &::= #panchorsdead($#lkill($Gamma$, $alpha_0$)$, $v$) and #panchorscontained($Gamma$, $v$) \
  #panchorscontained($Gamma$, $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$)
    &::= #panchorsdead($Gamma$, $v_c$) and #panchorscontained($Gamma$, $v_c$) \
  #panchorscontained($Gamma$, $#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$)
    &::= #panchorsdead($Gamma$, $v_c$) and #panchorscontained($Gamma$, $v_c$)
$
the other values requiring it of their child values (including the contents of bottoms and the
fields of ADT values).
$forall b thin v. thin (#ebinding($b$, $v$)) in #ebindings($Omega$) arrow.r.double
#panchorscontained($#lhext($Gamma$, $Omega$)$, $v$)$ is a conjunct of
the simulation invariant.

During lifetime ending, $#phiddenwf($Gamma$, $Omega$)$ and this conjunct become:
$
  #phiddenwfend($Gamma$, $Alpha$, $Omega$) ::= & #pnodup($#phidden($Omega$)$)
    and {#phidden($Omega$)} inter #plfts($Gamma$) = emptyset \
    & and forall x thin v. thin (#ebinding($x$, $v$)) in #ebindings($Omega$) arrow.r.double
      {#phidden($Omega$)} inter #plftsnl($#tobc($v$)$) = emptyset \
    & and forall b thin v. thin (#ebinding($b$, $v$)) in #ebindings($Omega$) arrow.r.double
      #panchorsdead($#lhext($#lkill($Gamma$, $Alpha$)$, $Omega$)$, $v$) \
    & and forall b thin v. thin (#ebinding($b$, $v$)) in #ebindings($Omega$) arrow.r.double
      #panchorscontained($#lhext($#lkill($Gamma$, $Alpha$)$, $Omega$)$, $v$)
$
together with $#pupwf($#lkill($Gamma$, $Alpha$)$, $Omega$)$.

= Environment refinement <sec-llbca-refinement>

Refinement is the reflexive-transitive closure of environment subtyping
and equality modulo compatible type annotations.

== Equality modulo compatible type annotations <sec-llbca-cyclic-refinement>

The $#prawcyclicrepr($cal(D)$, $v$, $v'$)$ judgement states that $v$ and $v'$
are equal modulo their type annotations, which must simply be compatible, and
modulo the visibility of their shared loans. The header of a folded ADT value
is kept identical, and a value may be unfolded (only if its constructor binds no
existential) but never folded.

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
      grid.cell(colspan: 2,
      $ #nrule(
        name: [EqModComp-MutableLoan],
        $#jcompat($cal(D)$, $tau_f$, $tau'_f$)$,
        $forall tau in tau'_s, #jcompat($cal(D)$, $tau'_f$, $tau$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$,
          $#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau'_f$, $tau'_s$)$)$,
      ) $),
      grid.cell(colspan: 2,
      $ #nrule(
        name: [EqModComp-MutableBorrow],
        $#jcompat($cal(D)$, $tau_p$, $tau'_p$)$,
        $#prawcyclicrepr($cal(D)$, $v_c$, $v'_c$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v_c$)$,
          $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau'_p$, $v'_c$)$)$,
      ) $),
      grid.cell(colspan: 2,
      $ #nrule(
        name: [EqModComp-DeadMutableBorrow],
        $#jcompat($cal(D)$, $tau_p$, $tau'_p$)$,
        $#jcompat($cal(D)$, $tau_c$, $tau'_c$)
          quad #prawcyclicrepr($cal(D)$, $v^?$, $v'^?$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v^?$)$,
          $#avdmb($alpha^?$, $tau_(p,0)$, $tau'_p$, $tau_(c,0)$, $tau'_c$, $v'^?$)$)$,
      ) $),
      grid.cell(colspan: 2,
      $ #nrule(
        name: [EqModComp-CyclicMutableLoan],
        $#jcompat($cal(D)$, $tau_f$, $tau'_f$)$,
        $forall tau in tau'_s, #jcompat($cal(D)$, $tau'_f$, $tau$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$,
          $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau'_f$, $tau'_s$)$)$,
      ) $),
      grid.cell(colspan: 2,
      $ #nrule(
        name: [EqModComp-CyclicMutableBorrow],
        $#jcompat($cal(D)$, $tau_p$, $tau'_p$)$,
        $#jcompat($cal(D)$, $tau_c$, $tau'_c$)$,
        $#prawcyclicrepr($cal(D)$, $v_c$, $v'_c$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$,
          $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau'_p$, $tau_(c,0)$, $tau'_c$, $v'_c$)$)$,
      ) $),
      grid.cell(colspan: 2,
      $ #nrule(
        name: [EqModComp-PinnedMutableBorrow],
        $#jcompat($cal(D)$, $tau_p$, $tau'_p$)$,
        $#jcompat($cal(D)$, $tau_c$, $tau'_c$)$,
        $#prawcyclicrepr($cal(D)$, $v_c$, $v'_c$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avpmb($ell$, $alpha_0$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_c$, $v_c$)$,
          $#avpmb($ell$, $alpha_0$, $beta^?$, $tau_(p,0)$, $tau'_p$, $tau'_c$, $v'_c$)$)$,
      ) $),
      grid.cell(colspan: 2,
      $ #nrule(
        name: [EqModComp-VirtualMutableLoan],
        $#prawcyclicrepr($cal(D)$, $v$, $v'$)$,
        $#jcompat($cal(D)$, $tau_f$, $tau'_f$)$,
        $forall tau in tau'_s, #jcompat($cal(D)$, $tau'_f$, $tau$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$,
          $#avvml($alpha_0$, $alpha$, $v'$, $tau'_f$, $tau'_s$)$)$,
      ) $),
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
        $#jcompat($cal(D)$, $tau$, $tau'$)
          quad #prawcyclicrepr($cal(D)$, $v^?$, $v'^?$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avdsb($alpha^?$, $tau_0$, $tau$, $v^?$)$,
          $#avdsb($alpha^?$, $tau_0$, $tau'$, $v'^?$)$)$,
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
        $(#kw("cons") arrow.l.r.double (#ov($alpha^?$), theta_0)^? = #pnone)
          quad (#kw("cons")' arrow.l.r.double (#ov($alpha'^?$), theta'_0)^? = #pnone)$,
        $forall (#ov($beta^?$), theta)^? in {(#ov($alpha^?$), theta_0)^?, (#ov($alpha'^?$), theta'_0)^?},
          forall #ov($gamma^?$), theta''.
          (#ov($beta^?$), theta)^? = #psome($(#ov($gamma^?$), theta'')$) arrow.r.double
          exists T_d. #dlookup($cal(D)$, $Tau$) = T_d and
          #ov($gamma^?$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length")$,
        $forall #ov($alpha^?$), theta_0, #ov($alpha'^?$), theta'_0.
          thin (#ov($alpha^?$), theta_0)^? = #psome($(#ov($alpha^?$), theta_0)$) and
          (#ov($alpha'^?$), theta'_0)^? = #psome($(#ov($alpha'^?$), theta'_0)$)
          arrow.r.double (#ov($alpha^?$), theta_0) = (#ov($alpha'^?$), theta'_0)$,
        $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
          quad forall j.
            #jcompat($cal(D)$, $tau_j$, $tau'_j$)
          quad #prawcyclicrepr($cal(D)$, $#ov($upsilon$)$, $#ov($upsilon'$)$)$,
        $not #kw("cons") and not #kw("cons")' arrow.r.double #ov($tau'_j$) = #ov($tau_j$)$,
        $#kw("cons") != #kw("cons")' arrow.r.double
          not #kw("cons") and exists T_d. thin #dlookup($cal(D)$, $Tau$) = T_d and #dconsexists($T_d$, $n$) = []$,
        $#ov($eta$) != [] arrow.r.double not #kw("cons") and not #kw("cons")'
          quad phi' = (phi and not #kw("cons")')
          quad zeta'^? = (#kw("if") #kw("cons")' #kw("then") #pnone #kw("else") zeta^?)$,
        $#prawcyclicrepr($cal(D)$,
          $#avadt($Tau$, $n$, $#kw("cons")$, $(#ov($alpha^?$), theta_0)^?$,
            $#ov($tau_j$)$, $#ov($upsilon$)$, $#ov($eta$)$, $zeta^?$, $phi$)$,
          $#avadt($Tau$, $n$, $#kw("cons")'$, $(#ov($alpha'^?$), theta'_0)^?$,
            $#ov($tau'_j$)$, $#ov($upsilon'$)$, $#ov($eta$)$, $zeta'^?$, $phi'$)$)$,
      ) $),
      grid.cell(colspan: 2,
      $ #nrule(
        name: [EqModComp-Variants],
        $#dlookup($cal(D)$, $Tau$) = T_d$,
        $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
          = #dfield($T_d$, "typeVars").#kw("length")
          quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
        $V.#kw("length") = V'.#kw("length") = #dfield($T_d$, "constructors").#kw("length")
          quad #vlookup($V'$, $n$) = #pnone$,
        $forall m. quad #vlookup($V$, $m$) != #pnone arrow.r.double #vlookup($V'$, $m$) != #pnone$,
        $forall m, #ov($mu_l$), #ov($mu'_l$). quad
          #vlookup($V$, $m$) = #psome($#ov($mu_l$)$) and #vlookup($V'$, $m$) = #psome($#ov($mu'_l$)$)
          arrow.r.double #ov($mu_l$).#kw("length") = #ov($mu'_l$).#kw("length")$,
        $forall m, #ov($mu_l$), #ov($mu'_l$). quad
          #vlookup($V$, $m$) = #psome($#ov($mu_l$)$) and #vlookup($V'$, $m$) = #psome($#ov($mu'_l$)$)
          arrow.r.double forall l. thin #jcompat($cal(D)$, $mu_l$, $mu'_l$)$,
        $sigma = {#dat($T_d$, "lifetimes", $i$) |-> emptyset,
          #dat($T_d$, "typeVars", $j$) |-> tau'_j}$,
        $forall m, #ov($mu'_l$). quad #vlookup($V$, $m$) = #pnone
          and #vlookup($V'$, $m$) = #psome($#ov($mu'_l$)$) arrow.r.double
          #ov($mu'_l$).#kw("length") = #dcons($T_d$, $m$).#kw("fields").#kw("length")$,
        $forall m, #ov($mu'_l$). quad #vlookup($V$, $m$) = #pnone
          and #vlookup($V'$, $m$) = #psome($#ov($mu'_l$)$) arrow.r.double
          forall l. thin #jcompat($cal(D)$, $#tsubst($sigma$, dconsfield($T_d$, $m$, $l$))$, $mu'_l$)$,
        $#prawcyclicrepr($cal(D)$, $#ov($upsilon$)$, $#ov($upsilon'$)$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avvariants($Tau$, $n$, $#ov($tau_j$)$, $#ov($upsilon$)$, $V$)$,
          $#avvariants($Tau$, $n$, $#ov($tau'_j$)$, $#ov($upsilon'$)$, $V'$)$)$,
      ) $),
      grid.cell(colspan: 2,
      $ #nrule(
        name: [EqModComp-Variants-Cons],
        $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
          quad forall j.
            #jcompat($cal(D)$, $tau_j$, $tau'_j$)
          quad #prawcyclicrepr($cal(D)$, $#ov($upsilon$)$, $#ov($upsilon'$)$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avvariants($Tau$, $n$, $#ov($tau_j$)$, $#ov($upsilon$)$, $V$)$,
          $#avadt($Tau$, $n$, $#lltrue$, $#pnone$, $#ov($tau'_j$)$, $#ov($upsilon'$)$, $[]$,
            $emptyset$, $#llfalse$)$)$,
      ) $),
      grid.cell(colspan: 2,
      $ #nrule(
        name: [EqModComp-FnPtr],
        $#jcompat($cal(D)$, $tau_"fn"$, $tau'_"fn"$)$,
        $#prawcyclicrepr($cal(D)$, $#avfnptr($f$, $#ov($tau$)$, $tau_"fn"$, $tau_("fn",0)$)$,
          $#avfnptr($f$, $#ov($tau$)$, $tau'_"fn"$, $tau_("fn",0)$)$)$,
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
          $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$, $#avite($s$, $b$, $v'$, $tau_(i,0)$, $tau'$)$)$,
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

In the proofs' checked refinement $#jcheckedrefine($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$, a subtyping step $v <: v'$ rewrites only a binding $i$ of the current frame: $i < |#ebindings($#ecurframe($Omega$)$)|$; every step keeps the type-variable payloads of the rewritten binding $v'$ frozen in $Gamma$: $forall pi thin a thin w. thin #jreadty($v'$, $pi$, $#avvar($a$, $w$)$) arrow.r.double #pvaluefrozen($Gamma$, $w$)$; and the step keeps unreserved every reserved loan of $v$ with $#kw("res") = #kw("false")$: its loan is the loan of a reserved loan of $v'$ with $#kw("res") = #kw("false")$; and the step keeps the fold anchors of $v$: $forall Gamma'. thin #panchorsdead($Gamma'$, $v$) arrow.r.double #panchorsdead($Gamma'$, $v'$) and (#panchorscontained($Gamma'$, $v$) arrow.r.double #panchorscontained($Gamma'$, $v'$))$; and the step keeps the folded fields of $v$: if $#jreadty($v'$, $Pi'$, $#avadt($Tau$, $n$, $#llfalse$, $(#ov($alpha'^?$), theta'_0)^?$, $#ov($tau'$)$, $#ov($upsilon'$)$, $#ov($eta$)$, $zeta'^?$, $phi'$)$)$ and $#ov($eta$) != []$, then $#jreadty($v$, $Pi$, $#avadt($Tau$, $n$, $#llfalse$, $(#ov($alpha^?$), theta_0)^?$, $#ov($tau$)$, $#ov($upsilon$)$, $#ov($eta$)$, $zeta^?$, $phi$)$)$ for some $Pi$ with $#ov($upsilon'$) = #ov($upsilon$)$ or $#ov($upsilon'$) = #box[#raw("strict_view")$(#ov($upsilon$))$]$, and every lifetime in the hidden lifetimes of a folded value read in $v$ at a strict prefix of $Pi$ is in those of a folded value read in $v'$ at a strict prefix of $Pi'$. A cyclic representation step moreover keeps $v$ along its folded spines: a node a folded spine leaves keeps its kind and annotations and its children are so related, and any other node of $v'$ at a folded spine of $v$ is left by no folded spine and is a mutable loan of initial lifetime $alpha_0$ exactly when the node of $v$ is.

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
  & #pexpand($s$, $b$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v^?$)$) ::= \
  & quad #avdmb($alpha^?$, $#pexpand($s$, $b$, $tau_(p,0)$)$, $#pexpand($s$, $b$, $tau_p$)$,
    $#pexpand($s$, $b$, $tau_(c,0)$)$, $#pexpand($s$, $b$, $tau_c$)$, $#pexpand($s$, $b$, $v^?$)$) \
  & #pexpand($s$, $b$, $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$) ::= \
  & quad #avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $#pexpand($s$, $b$, $tau_f$)$, $#pexpand($s$, $b$, $tau_s$)$) \
  & #pexpand($s$, $b$, $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v$)$) ::= \
  & quad #avcmb($ell$, $Alpha_c$, $alpha^?$, $#pexpand($s$, $b$, $tau_(p,0)$)$, $#pexpand($s$, $b$, $tau_p$)$,
    $#pexpand($s$, $b$, $tau_(c,0)$)$, $#pexpand($s$, $b$, $tau_c$)$, $#pexpand($s$, $b$, $v$)$) \
  & #pexpand($s$, $b$, $#avpmb($ell$, $alpha_0$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_c$, $v$)$) ::= \
  & quad #avpmb($ell$, $alpha_0$, $beta^?$, $#pexpand($s$, $b$, $tau_(p,0)$)$, $#pexpand($s$, $b$, $tau_p$)$,
    $#pexpand($s$, $b$, $tau_c$)$, $#pexpand($s$, $b$, $v$)$) \
  & #pexpand($s$, $b$, $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$) ::= \
  & quad #avvml($alpha_0$, $alpha$, $#pexpand($s$, $b$, $v$)$, $#pexpand($s$, $b$, $tau_f$)$, $#pexpand($s$, $b$, $tau_s$)$) \
  & #pexpand($s$, $b$, $#avfml($alpha^?$, $v$)$) ::= #avfml($alpha^?$, $#pexpand($s$, $b$, $v$)$) \
  & #pexpand($s$, $b$, $#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$)$) ::= \
  & quad #avsl($#kw("vis")$, $ell$, $alpha^?$, $#pexpand($s$, $b$, $v$)$) \
  & #pexpand($s$, $b$, $#avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$) ::= \
  & quad #avsb($ell$, $alpha_0$, $#pexpand($s$, $b$, $tau_0$)$, $alpha^?$, $#pexpand($s$, $b$, $tau$)$) \
  & #pexpand($s$, $b$, $#avdsb($alpha^?$, $tau_0$, $tau$, $v^?$)$) ::= \
  & quad #avdsb($alpha^?$, $#pexpand($s$, $b$, $tau_0$)$, $#pexpand($s$, $b$, $tau$)$, $#pexpand($s$, $b$, $v^?$)$) \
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
  & #pexpand($s$, $b$, $#avadt($Tau$, $n$, $#lltrue$, $(#ov($alpha^?$), theta_0)^?$, $#ov($tau$)$, $#ov($v$)$, $#ov($eta$)$, $zeta^?$, $phi$)$) ::= \
  & quad #avadt($Tau$, $n$, $#lltrue$, $(#ov($alpha^?$), theta_0)^?$, $#ov($tau$)$, $#pexpand($s$, $b$, $#ov($v$)$)$, $#ov($eta$)$, $zeta^?$, $phi$) \
  & #pexpand($s$, $b$, $#avadt($Tau$, $n$, $#llfalse$, $(#ov($alpha^?$), theta_0)^?$, $#ov($tau$)$, $#ov($v$)$, $#ov($eta$)$, $zeta^?$, $phi$)$) ::= \
  & quad #avadt($Tau$, $n$, $#llfalse$, $(#ov($alpha^?$), #pexpand($s$, $b$, $theta_0$))^?$, $#pexpand($s$, $b$, $#ov($tau$)$)$, $#pexpand($s$, $b$, $#ov($v$)$)$, $#ov($eta$)$, $zeta^?$, $phi$) \
  & #pexpand($s$, $b$, $#avvariants($Tau$, $n$, $#ov($tau$)$, $#ov($v$)$, $V$)$) ::= \
  & quad #avvariants($Tau$, $n$, $#ov($tau$)$, $#pexpand($s$, $b$, $#ov($v$)$)$, $#pexpand($s$, $b$, $V$)$) \
  & #pexpand($s$, $b$, $#avbot($v^?$, $tau$)$) ::= #avbot($#pexpand($s$, $b$, $v^?$)$, $tau$) \
  & #pexpand($s$, $b$, $#avfnptr($f$, $#ov($tau$)$, $tau_"fn"$, $tau_("fn",0)$)$) ::=
    #avfnptr($f$, $#ov($tau$)$, $#pexpand($s$, $b$, $tau_"fn"$)$, $#pexpand($s$, $b$, $tau_("fn",0)$)$) \
  & #pexpand($s$, $b$, $#avite($s'$, $b'$, $v$, $tau_(i,0)$, $tau$)$) ::= \
  & quad #kw("if") thin s = s' thin #kw("then") thin #pexpand($s$, $b$, $v$) \
  & quad #kw("else") thin #avite($s'$, $b'$, $#pexpand($s$, $b$, $v$)$, $#pexpand($s$, $b$, $tau_(i,0)$)$, $#pexpand($s$, $b$, $tau$)$)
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
    & #ooutoffuel && "the fuel index was exhausted" \
    & #oabort && "the program aborted" \
    & #ostate($r$, $Gamma$, $Omega$) && "control given back with " r \
$

Design invariant: every rule producing #oabort has a deterministic trigger (an
#eabort statement, an aborted callee, or a division by zero or signed overflow
in _Rv-BinOp-Abort_), since the simulation of BC
(@sec-llbca-bc-sim) places no constraint on #oabort.

The value overwritten by _Eval-Assign_, _Eval-Free_ and the returning call rules is checked
forgettable in the hidden extension, as for the environment-level checks. The returning
call rules likewise widen the callee's output in the hidden extension
($#lhext($Gamma'$, $Omega'_1$)$), and check the callee's bindings forgettable in the hidden
extension of the callee's final environment with the output.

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
  #lunfreeze($Gamma$, $F$) ::= {#kw("live") = Gamma.#kw("live"), thin
    #kw("frozen") = Gamma.#kw("frozen") inter F, thin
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
or environment $x$, ignoring layout annotations. For an environment, this collects lifetimes from its values, including their
embedded BC types.

$
  #psubstfresh($sigma$, $f_d$, $Gamma$, $#ov($alpha$)$, $#ov($tau_j$)$, $Omega$) ::=
    & (forall beta beta' in.not #dfield($f_d$, "lifetimes"), thin
      sigma(beta) = sigma(beta') arrow.r.double beta = beta') and \
    & (forall beta in.not #dfield($f_d$, "lifetimes"), thin
      not (#jlftlive($Gamma$, $sigma(beta)$))
      and sigma(beta) in.not #ov($alpha$) \
    & quad and (forall j, thin sigma(beta) in.not #plfts($tau_j$))
      and sigma(beta) in.not #plfts($Omega$))
$

Calling a function pointer $#avfnptr($f$, $#ov($tau_j$)$, $tau_"fn"$, $tau_("fn",0)$)$
(#box[Eval-CallPtr-Body-Return]) is similar to a regular call, but the lifetime
parameters of $f$ are instantiated with any live lifetimes satisfying its constraints
(the lifetimes $#ov($alpha_l$)$ of the statement are only used by BC), and some
lifetimes of the type arguments may have ended (they are $emptyset$). We thus
allow a reorganization before the call, to introduce the lifetimes and the
constraints we need (in practice: a fresh lifetime $gamma$ which is shorter than
all the live lifetimes), and we replace all the dead lifetimes of the type arguments
(in particular $emptyset$) with this single $gamma$
($#preplacedead($Gamma_0$, $gamma$, $#lsubst($rho$, $tau_j$)$)$, as in BC's _Subtype-FnPtr_), after
mapping the lifetimes of the type arguments through a lifetime map
$rho : #kw("Lifetime") arrow #kw("Lifetime")$
(in the simulation: collapsing hidden lifetimes reached along the fold anchors of $Omega_r$ to their
visible anchor roots and cloning caller-eliminated lifetimes to fresh copies so they do not collide
with the upward hidden constraints of $Omega_r$). After the call, we allow
a reorganization from $Gamma_("out",0)$ to $Gamma_"out"$ (in
practice: we end $gamma$).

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
      $#jforgetv($cal(D)$, $Delta$, $#lhext($Gamma$, $(\_ |-> v_"rv", Omega_1)$)$,
          $emptyset$, $#kw("false")$, $v_"dest"$)
        quad #jcompat($cal(D)$, $v_"rv"$, $v_"dest"$)$,
      $#poverwritable($(\_ |-> v_"rv", Omega_1)$, $v_"dest"$)$,
      $#jwrite($Omega_1$, $pi_"dest"$, $v_"rv"$, $Omega_2$)
        quad Omega' = #epushanon($Omega_2$, $v_"dest"$)$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n$,
        $#eassign($p$, $r v$)$, $#ostate($#runit$, $Gamma$, $Omega'$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Assign-Abort],
      $#jevalabort($cal(D)$, $Delta$, $Gamma$, $Omega$, $r v$)$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n$,
        $#eassign($p$, $r v$)$, $#oabort$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Free],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $#avbox($v$)$, $pi$)$,
      $#jforgetv($cal(D)$, $Delta$, $#lhext($Gamma$, $Omega$)$,
          $emptyset$, $#kw("false")$, $v$)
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
        $#eswitch($p$, $| #ov($l i t_i arrow.r b_i$)$,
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
        $#eswitch($p$, $| #ov($l i t_i arrow.r b_i$)$,
          $| \_ arrow.r b_"other"$)$, $o$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Match],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$,
        avadt($Tau$, $c$, $#kw("cons")$, $(#ov($alpha^?$), theta_0)^?$,
          $#ov($tau$)$, $#ov($v$)$, $#ov($eta_m$)$, $zeta^?$, $phi$), $pi$)
        quad n_l = c$,
      $#ov($eta_m$) != [] arrow.r.double #pnoshared($Omega$, $pi$)
        and #lhext($Gamma$, $Omega$) tack.r #ldead($zeta^?$)$,
      $#pfreshv($#ov($eta_m$).#kw("length")$, $#ov($gamma_m$)$,
        $#plfts($Gamma$) union (#plftsnl($Omega$) without {#ov($eta_m$)})$)
        quad rho = {eta_m |-> gamma_m}$,
      $U = {gamma <= beta in #eup($(#prename($rho$, $Omega$))$) | gamma in {#ov($gamma_m$)}}
        quad Gamma_l = #lextend($Gamma$, $#ov($gamma_m$)$, $U$)$,
      $#ov($eta_m$) = [] arrow.r.double Omega_r = Omega$,
      $#ov($eta_m$) != [] arrow.r.double exists Omega_w, thin #jwrite($(#prename($rho$, $Omega$))$, $pi$,
        $#avadt($Tau$, $c$, $#lltrue$, $#pnone$, $#ov($tau$)$, $#prename($rho$, $#ov($v$)$)$, $[]$, $emptyset$, $#llfalse$)$,
        $Omega_w$)
        and Omega_r = #ewithup($Omega_w$, $#eup($(#prename($rho$, $Omega$))$) without U$)$,
      $#jrefine($cal(D)$, $Delta$, $Gamma_l$, $Omega_r$, $Omega_l$)
        quad #pvariantsvalid($Gamma_l$, $Omega_l$)$,
      $#jevalblockfuel($cal(D)$, $Delta$, $Gamma_l$, $Omega_l$, $n$, $b_l$, $o$)$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n$,
        $#ematch($p$, $| #ov($#dcons($Tau$, $n_l$) arrow.r b_l$)$)$, $o$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Match-Variants],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$,
        $#avvariants($Tau$, $c$, $#ov($tau$)$, $#ov($v$)$, $V$)$, $pi$)
        quad n_l = c$,
      $#jrefine($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega_l$)
        quad #pvariantsvalid($Gamma$, $Omega_l$)$,
      $#jevalblockfuel($cal(D)$, $Delta$, $Gamma$, $Omega_l$, $n$, $b_l$, $o$)$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n$,
        $#ematch($p$, $| #ov($#dcons($Tau$, $n_l$) arrow.r b_l$)$)$, $o$)$,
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
      $#jallvalid($Gamma_1$, $Omega_1$)
        quad #pvariantsvalid($Gamma_1$, $Omega_1$)$,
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
      $#jallvalid($Gamma_1$, $Omega_1$)
        quad #pvariantsvalid($Gamma_1$, $Omega_1$)$,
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
        quad #ov($alpha_i$).#kw("length") = #dfield($f_d$, "lifetimes").#kw("length")
        quad #ov($tau_j$).#kw("length") = #dfield($f_d$, "typeVars").#kw("length")$,
      $forall j, thin #pwellformed($cal(D)$, $#tobc($Delta$)$, $tau_j$)$,
      $m = #ov($o p_k$).#kw("length") = #dfield($f_d$, "inputs").#kw("length")
        quad forall i, thin sigma(#dat($f_d$, "lifetimes", $i$)) = alpha_i
        quad forall j, thin sigma(#dat($f_d$, "typeVars", $j$)) = tau_j$,
      $forall k < m, thin #jeval($cal(D)$, $Delta$, $Gamma$,
          $(\_ |-> v_(k-1), ..., \_ |-> v_0, Omega_k)$,
          $o p_k$, $v_k$,
          $(\_ |-> v_(k-1), ..., \_ |-> v_0, Omega_(k+1))$)$,
      $forall k < m, thin #phas_type($cal(D)$, $Delta$, $Gamma$, $emptyset$,
        $v_k$, $#tsubst($sigma$, $(#dat($f_d$, "inputs", $k$)).#kw("type")$)$)$,
      $#psubstfresh($sigma$, $f_d$, $Gamma$, $#ov($alpha_i$)$, $#ov($tau_j$)$,
          $Omega_m$)$,
      $Gamma_1 = #lfreezeall($Gamma$)
        quad #jsubenv($cal(D)$, $Delta$, $Gamma_1$,
          $(#denvcall($f_d$, $sigma$, $#ov($v_k$)$), #eframe, Omega_m)$, $Omega_e$)
        quad Omega_e = Omega_c, #eframe, Omega_m$,
      $#pvariantsvalid($Gamma_1$, $Omega_e$)$,
      $#jevalblockfuel($cal(D)$, $Delta$, $Gamma_1$, $Omega_e$, $n$,
        $#tsubst($sigma$, $#dfield($f_d$, "body")$)$,
        $#ostate($#rreturn$, $Gamma'$, $Omega'_1$)$)
        quad Gamma_1.#kw("live") subset.eq Gamma'.#kw("live")
        quad Gamma_1.#kw("frozen") subset.eq Gamma'.#kw("frozen")$,
      $forall alpha thin beta, thin #jlftlive($Gamma_1$, $alpha$) arrow.r.double
        #jlftlive($Gamma_1$, $beta$) arrow.r.double
        #jlftle($Gamma_1$, $alpha$, $beta$) arrow.r.double #jlftle($Gamma'$, $alpha$, $beta$)
        quad Gamma_"out" = #lunfreeze($Gamma'$, $Gamma.#kw("frozen")$)$,
      $#jplaceg($Gamma'$, $Omega'_1$, $#xout$, $#kmut$, $v_o$, $pi_o$)
        quad #jsubv($cal(D)$, $Delta$, $#lhext($Gamma'$, $Omega'_1$)$,
          $emptyset$, $#loansOf($Omega'_1$)$, $v_o$, $v_"out"$)
        quad #jwrite($Omega'_1$, $pi_o$, $v_"out"$, $Omega'_2$)$,
      $#pvariantsvalid($Gamma_"out"$, $v_"out"$)$,
      $forall (#ebinding($b$, $v$)) in #ebindings($#ecurframe($Omega'_2$)$),
        thin #poverwritable($Omega'_2$, $v$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma'$, $Omega'_2$, $#emove($#xout$)$,
        $v_"out"$, $Omega'_3$)$,
      $forall (#ebinding($b$, $v$)) in #ebindings($#ecurframe($Omega'_3$)$),
        thin #jforgetv($cal(D)$, $Delta$, $#lhext($Gamma'$, $(\_ |-> v_"out", Omega'_3)$)$, $emptyset$,
          $#kw("false")$, $v$)$,
      $Omega'_4 = #epopframe($Omega'_3$)
        quad #jplaceg($Gamma_"out"$, $Omega'_4$, $p$, $#kmut$,
          $v_"dest"$, $pi_"dest"$)
        quad #jcompat($cal(D)$, $v_"out"$, $v_"dest"$)$,
      $#jforgetv($cal(D)$, $Delta$,
          $#lhext($Gamma_"out"$, $(\_ |-> v_"out", Omega'_4)$)$,
          $emptyset$, $#kw("false")$, $v_"dest"$)$,
      $#poverwritable($(\_ |-> v_"out", Omega'_4)$, $v_"dest"$)$,
      $#jwrite($Omega'_4$, $pi_"dest"$, $v_"out"$, $Omega'_5$)
        quad Omega'' = #epushanon($Omega'_5$, $v_"dest"$)$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega_0$, $n + 1$,
        $#ecall($p$, $f$, $#ov($alpha_i$)$, $#ov($tau_j$)$, $#ov($o p_k$)$)$,
        $#ostate($#runit$, $Gamma_"out"$, $Omega''$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Call-Body-Stop],
      $#dlookup($cal(D)$, $f$) = f_d
        quad #ov($alpha_i$).#kw("length") = #dfield($f_d$, "lifetimes").#kw("length")
        quad #ov($tau_j$).#kw("length") = #dfield($f_d$, "typeVars").#kw("length")$,
      $forall j, thin #pwellformed($cal(D)$, $#tobc($Delta$)$, $tau_j$)$,
      $m = #ov($o p_k$).#kw("length") = #dfield($f_d$, "inputs").#kw("length")
        quad forall i, thin sigma(#dat($f_d$, "lifetimes", $i$)) = alpha_i
        quad forall j, thin sigma(#dat($f_d$, "typeVars", $j$)) = tau_j$,
      $forall k < m, thin #jeval($cal(D)$, $Delta$, $Gamma$,
          $(\_ |-> v_(k-1), ..., \_ |-> v_0, Omega_k)$,
          $o p_k$, $v_k$,
          $(\_ |-> v_(k-1), ..., \_ |-> v_0, Omega_(k+1))$)$,
      $forall k < m, thin #phas_type($cal(D)$, $Delta$, $Gamma$, $emptyset$,
        $v_k$, $#tsubst($sigma$, $(#dat($f_d$, "inputs", $k$)).#kw("type")$)$)$,
      $#psubstfresh($sigma$, $f_d$, $Gamma$, $#ov($alpha_i$)$, $#ov($tau_j$)$,
          $Omega_m$)$,
      $Gamma_1 = #lfreezeall($Gamma$)
        quad #jsubenv($cal(D)$, $Delta$, $Gamma_1$,
          $(#denvcall($f_d$, $sigma$, $#ov($v_k$)$), #eframe, Omega_m)$, $Omega_e$)
        quad Omega_e = Omega_c, #eframe, Omega_m$,
      $#pvariantsvalid($Gamma_1$, $Omega_e$)$,
      $#jevalblockfuel($cal(D)$, $Delta$, $Gamma_1$, $Omega_e$, $n$,
        $#tsubst($sigma$, $#dfield($f_d$, "body")$)$, $o$)
        quad #oisabort($o$) or #oisoutoffuel($o$)$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega_0$, $n + 1$,
        $#ecall($p$, $f$, $#ov($alpha_i$)$, $#ov($tau_j$)$, $#ov($o p_k$)$)$, $o$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-CallPtr-OutOfFuel],
      $$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $0$,
        $#ecallptr($p$, $o p_f$, $#ov($alpha$)$, $#ov($o p$)$)$, $#ooutoffuel$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-CallPtr-Body-Return],
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma_0$, $Omega_r$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma_0$, $Omega_r$, $o p_f$,
        $#avfnptr($f$, $#ov($tau_j$)$, $tau_"fn"$, $tau_("fn",0)$)$, $Omega_0$)
        quad #jlftlive($Gamma_0$, $gamma$)$,
      $#dlookup($cal(D)$, $f$) = f_d
        quad m = #ov($o p_k$).#kw("length") = #dfield($f_d$, "inputs").#kw("length")$,
      $#ov($tau_j$).#kw("length") = #dfield($f_d$, "typeVars").#kw("length")$,
      $forall i, thin #jlftlive($Gamma_0$, $sigma(#dat($f_d$, "lifetimes", $i$))$)$,
      $forall j, thin sigma(#dat($f_d$, "typeVars", $j$)) =
          #preplacedead($Gamma_0$, $gamma$, $#lsubst($rho$, $tau_j$)$)$,
      $forall k < m, thin #jeval($cal(D)$, $Delta$, $Gamma_0$,
          $(\_ |-> v_(k-1), ..., \_ |-> v_0, Omega_k)$,
          $o p_k$, $v_k$,
          $(\_ |-> v_(k-1), ..., \_ |-> v_0, Omega_(k+1))$)$,
      $forall k < m, thin #phas_type($cal(D)$, $Delta$, $Gamma_0$, $emptyset$,
        $v_k$, $#tsubst($sigma$, $(#dat($f_d$, "inputs", $k$)).#kw("type")$)$)$,
      $forall j, thin #pwellformed($cal(D)$, $#tobc($Delta$)$, $sigma(#dat($f_d$, "typeVars", $j$))$)
        quad forall (alpha <= beta) in #dfield($f_d$, "lifetimeConstraints"), thin
        #jlftle($Gamma_0$, $sigma(alpha)$, $sigma(beta)$)$,
      $#psubstfresh($sigma$, $f_d$, $Gamma_0$, $#ov($sigma(#dat($f_d$, "lifetimes", $i$))$)$,
          $#ov($sigma(#dat($f_d$, "typeVars", $j$))$)$, $Omega_m$)$,
      $Gamma_1 = #lfreezeall($Gamma_0$)
        quad #jsubenv($cal(D)$, $Delta$, $Gamma_1$,
          $(#denvcall($f_d$, $sigma$, $#ov($v_k$)$), #eframe, Omega_m)$, $Omega_e$)
        quad Omega_e = Omega_c, #eframe, Omega_m$,
      $#pvariantsvalid($Gamma_1$, $Omega_e$)$,
      $#jevalblockfuel($cal(D)$, $Delta$, $Gamma_1$, $Omega_e$, $n$,
        $#tsubst($sigma$, $#dfield($f_d$, "body")$)$,
        $#ostate($#rreturn$, $Gamma'$, $Omega'_1$)$)
        quad Gamma_1.#kw("live") subset.eq Gamma'.#kw("live")
        quad Gamma_1.#kw("frozen") subset.eq Gamma'.#kw("frozen")$,
      $forall alpha thin beta, thin #jlftlive($Gamma_1$, $alpha$) arrow.r.double
        #jlftlive($Gamma_1$, $beta$) arrow.r.double
        #jlftle($Gamma_1$, $alpha$, $beta$) arrow.r.double #jlftle($Gamma'$, $alpha$, $beta$)
        quad Gamma_("out",0) = #lunfreeze($Gamma'$, $Gamma_0.#kw("frozen")$)$,
      $#jplaceg($Gamma'$, $Omega'_1$, $#xout$, $#kmut$, $v_o$, $pi_o$)
        quad #jsubv($cal(D)$, $Delta$, $#lhext($Gamma'$, $Omega'_1$)$,
          $emptyset$, $#loansOf($Omega'_1$)$, $v_o$, $v_"out"$)
        quad #jwrite($Omega'_1$, $pi_o$, $v_"out"$, $Omega'_2$)$,
      $#pvariantsvalid($Gamma_("out",0)$, $v_"out"$)$,
      $forall (#ebinding($b$, $v$)) in #ebindings($#ecurframe($Omega'_2$)$),
        thin #poverwritable($Omega'_2$, $v$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma'$, $Omega'_2$, $#emove($#xout$)$,
        $v_"out"$, $Omega'_3$)$,
      $forall (#ebinding($b$, $v$)) in #ebindings($#ecurframe($Omega'_3$)$),
        thin #jforgetv($cal(D)$, $Delta$, $#lhext($Gamma'$, $(\_ |-> v_"out", Omega'_3)$)$, $emptyset$,
          $#kw("false")$, $v$)$,
      $Omega'_4 = #epopframe($Omega'_3$)
        quad #jplaceg($Gamma_("out",0)$, $Omega'_4$, $p$, $#kmut$,
          $v_"dest"$, $pi_"dest"$)
        quad #jcompat($cal(D)$, $v_"out"$, $v_"dest"$)$,
      $#jforgetv($cal(D)$, $Delta$,
          $#lhext($Gamma_("out",0)$, $(\_ |-> v_"out", Omega'_4)$)$,
          $emptyset$, $#kw("false")$, $v_"dest"$)$,
      $#poverwritable($(\_ |-> v_"out", Omega'_4)$, $v_"dest"$)$,
      $#jwrite($Omega'_4$, $pi_"dest"$, $v_"out"$, $Omega'_5$)
        quad Omega'_6 = #epushanon($Omega'_5$, $v_"dest"$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma_("out",0)$, $Omega'_6$, $Gamma_"out"$, $Omega''$)$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n + 1$,
        $#ecallptr($p$, $o p_f$, $#ov($alpha_l$)$, $#ov($o p_k$)$)$,
        $#ostate($#runit$, $Gamma_"out"$, $Omega''$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-CallPtr-Body-Stop],
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma_0$, $Omega_r$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma_0$, $Omega_r$, $o p_f$,
        $#avfnptr($f$, $#ov($tau_j$)$, $tau_"fn"$, $tau_("fn",0)$)$, $Omega_0$)
        quad #jlftlive($Gamma_0$, $gamma$)$,
      $#dlookup($cal(D)$, $f$) = f_d
        quad m = #ov($o p_k$).#kw("length") = #dfield($f_d$, "inputs").#kw("length")$,
      $#ov($tau_j$).#kw("length") = #dfield($f_d$, "typeVars").#kw("length")$,
      $forall i, thin #jlftlive($Gamma_0$, $sigma(#dat($f_d$, "lifetimes", $i$))$)$,
      $forall j, thin sigma(#dat($f_d$, "typeVars", $j$)) =
          #preplacedead($Gamma_0$, $gamma$, $#lsubst($rho$, $tau_j$)$)$,
      $forall k < m, thin #jeval($cal(D)$, $Delta$, $Gamma_0$,
          $(\_ |-> v_(k-1), ..., \_ |-> v_0, Omega_k)$,
          $o p_k$, $v_k$,
          $(\_ |-> v_(k-1), ..., \_ |-> v_0, Omega_(k+1))$)$,
      $forall k < m, thin #phas_type($cal(D)$, $Delta$, $Gamma_0$, $emptyset$,
        $v_k$, $#tsubst($sigma$, $(#dat($f_d$, "inputs", $k$)).#kw("type")$)$)$,
      $forall j, thin #pwellformed($cal(D)$, $#tobc($Delta$)$, $sigma(#dat($f_d$, "typeVars", $j$))$)
        quad forall (alpha <= beta) in #dfield($f_d$, "lifetimeConstraints"), thin
        #jlftle($Gamma_0$, $sigma(alpha)$, $sigma(beta)$)$,
      $#psubstfresh($sigma$, $f_d$, $Gamma_0$, $#ov($sigma(#dat($f_d$, "lifetimes", $i$))$)$,
          $#ov($sigma(#dat($f_d$, "typeVars", $j$))$)$, $Omega_m$)$,
      $Gamma_1 = #lfreezeall($Gamma_0$)
        quad #jsubenv($cal(D)$, $Delta$, $Gamma_1$,
          $(#denvcall($f_d$, $sigma$, $#ov($v_k$)$), #eframe, Omega_m)$, $Omega_e$)
        quad Omega_e = Omega_c, #eframe, Omega_m$,
      $#pvariantsvalid($Gamma_1$, $Omega_e$)$,
      $#jevalblockfuel($cal(D)$, $Delta$, $Gamma_1$, $Omega_e$, $n$,
        $#tsubst($sigma$, $#dfield($f_d$, "body")$)$, $o$)
        quad #oisabort($o$) or #oisoutoffuel($o$)$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n + 1$,
        $#ecallptr($p$, $o p_f$, $#ov($alpha_l$)$, $#ov($o p_k$)$)$, $o$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Switch-Symbolic],
      $#jplaceg($Gamma$, $#tobc($Omega$)$, $p$, $#kimmut$,
        $#tsymb($s$, $#tbool$)$, $pi_"BC"$)$,
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$,
        $#avliteral($#kw("transparent")$, $c : #tbool$, symbol: $(s', #kw("vis"))^?$)$, $pi$)$,
      $Omega_c = #pexpand($s$, $c$, $Omega$)
        quad #jevalblockfuel($cal(D)$, $Delta$, $Gamma$, $Omega_c$, $n$, $b_c$, $o$)$,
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

== Simulation of BC <sec-llbca-bc-sim>

We write $#kw("sim_inv") (cal(D), Delta, Gamma, Omega)$ for the simulation
invariant. It is the conjunction of: the local well-formedness of the bindings of $Omega$ and the
links between its loans and borrows, in
$#lhext($Gamma$, $Omega$)$; the agreement of its symbolic identifiers, read anywhere in $Omega$: two
literals with one symbolic identifier have the same value, a literal with symbolic identifier $s$ has the
value $b$ of every conditional value $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$, and two conditional values
on one symbolic identifier hold the same branch (the _conditional agreement_); $#jallvalid($Gamma$, $Omega$)$; the forgettability of its anonymous
bindings; $#pouterfrozen($Gamma$, $Omega$)$; $#pouteranchor($Gamma$, $Omega$)$;
$#pouterunexposed($cal(D)$, $Gamma$, $Omega$)$; $#pouternfsyn($Gamma$, $Omega$)$;
$#poutermbsyn($Gamma$, $Omega$)$; $#prbhiddeneq($Omega$)$;
$#pclosedcycles($Omega$)$; the absence of a
borrow-dependency cycle that crosses no pointer indirection; and, from
@sec-llbca-hidden, $#phiddenwf($Gamma$, $Omega$)$, $#pupwf($Gamma$, $Omega$)$, the contained fold anchors,
$#phiddenpinned($Gamma$, $Omega$)$, $#ppinnedlinks($cal(D)$, $Delta$, $Gamma$, $Omega$)$,
$#pfrozenkillsteps($cal(D)$, $Delta$, $Gamma$, $Omega$)$,
$#pfksviewhid($cal(D)$, $Delta$, $Gamma$, $Omega$)$,
$#pouterprotforms($cal(D)$, $Delta$, $Gamma$, $Omega$)$,
$#pouterrevealed($cal(D)$, $Delta$, $Gamma$, $Omega$)$, $#pvarfrozen($Gamma$, $Omega$)$,
$#panchorsacyclic($Omega$)$, $#ppmbanchorshidden($Gamma$, $Omega$)$, $#pphifoldexists($Omega$)$,
$#ppromiselanded($cal(D)$, $Gamma$, $Omega$)$ and $#ploanslanded($cal(D)$, $Gamma$, $Omega$)$. It implies $#pdeadforms($cal(D)$, $Delta$, $Gamma$, $[]$, $Omega$)$,
$#ppinneddeadforms($cal(D)$, $Delta$, $Gamma$, $Omega$)$,
$#pdeadformsouter($cal(D)$, $Delta$, $Gamma$, $Omega$)$,
$#pdeadformsanon($cal(D)$, $Delta$, $Gamma$, $[]$, $Omega$)$ and
$#punfitfrozen($cal(D)$, $Delta$, $Gamma$, $Omega$)$.
The current-frame clauses of $#ppromiselanded($cal(D)$, $Gamma$, $Omega$)$ and $#ploanslanded($cal(D)$, $Gamma$,
$Omega$)$ follow from the other conjuncts and the clauses of the frames below the
current one (@sec-llbca-hidden, _Promise-landed borrows and landed loans_); only the latter carry information.
The held clauses below are current-frame clauses too (their derivation for $H != []$ is argued, not proved).
The simulation invariant is stated between statements, where no operand value is held. While an operand is
evaluated, it holds with the held values $H$ in place of $[]$, and every other conjunct on $Omega_H$, except the
forgettability of the anonymous bindings, which ranges over the anonymous bindings of $Omega$ only (in
$#lhext($Gamma$, $Omega_H$)$); the third conjunct of $#phiddenwf($Gamma$, $Omega_H$)$ also ranges over the held
values: $forall v in H. thin {#phidden($Omega_H$)} inter #plftsnl($#tobc($v$)$) = emptyset$;
the third conjunct of $#phiddenpinned($Gamma$, $Omega_H$)$ also ranges over the held values
(at paths inside $v in H$ pinnable for $alpha$ in $Omega_H$); and the held
loans are landed, $#pheldlanded($cal(D)$, $H$, $Omega_H$)$: for every $v in H$ and every landing subject of $v$ at $P$
(as in $#ploanslanded($cal(D)$, $Gamma$, $Omega$)$) whose lifetime $alpha_0$ is in $#phidden($Omega_H$)$, $P$ satisfies
the conclusion of $#ploanslanded($cal(D)$, $Gamma$, $Omega_H$)$ in $v$ for a binding of the current frame (with the
hiding-shape disjunct; vacuous when $H = []$); and likewise
$#pheldpromise($cal(D)$, $H$, $Omega_H$)$: for every $v in H$ and every exposed MB of $v$ whose initial lifetime
or view is in $#phidden($Omega_H$)$, every landing subject of its content whose lifetime is in
$#phidden($Omega_H$)$ satisfies the conclusion of $#ppromiselanded($cal(D)$, $Gamma$, $Omega_H$)$ in $v$.

*Caller frames.* Inside a function body, the simulation also carries facts about the frames below the
current one (those of the callers). For $k >= 0$, let $Omega^((k))$ be $Omega$ with its $k$ innermost frames
removed; its _outer_ bindings are those outside its current frame. Each depth $k$ has a set $Phi(k)$ of lifetimes
already present when the frames read at depth $k$ became outer, and the carry is stated for a family $L(k)$ of
lifetimes; an MB of initial lifetime $alpha_0$ and view $alpha^?$ is _tracked_ at depth $k$ when $alpha_0$ or the
lifetime of $alpha^?$ is in $L(k) without Phi(k)$. An MB at $S$ of $v$ is _wrap-crossable_,
$#pwrapcross($cal(D)$, $v$, $S$)$, when $S = Q pconcat [#kw("field") k] pconcat R$ for a folded ADT value at a
folded spine $Q$ of $v$ whose field $k$ has a path $R pconcat [pderef] pconcat P_2$ entering only boxes, MBs,
tuples, conditional values and the contents of the loans a folded spine enters, while the declared type of
field $k$ (instantiated with the value's own header, type arguments and existential lifetimes) reaches a $bot$
along the BC projection of $R pconcat [pderef] pconcat P_2$ (loans and conditionals erased, either branch of a
conditional type entered):
$
  & #ptrackedx($cal(D)$, $L$, $Phi$, $Omega$) ::= forall k thin (#ebinding($x$, $v$)) thin S.
    thin (#ebinding($x$, $v$)) "is an outer binding of" Omega^((k)) \
  & quad and #jread($v$, $S$, $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $w$)$)
    and "the MB is tracked at depth" k and "the MB at" S "is exposed"
    arrow.r.double not #pwrapcross($cal(D)$, $v$, $S$)
$
A step from $(Xi, Omega)$ to $(Xi', Omega')$ _carries_ the family $L$ when, if
$Gamma_0.#kw("frozen") subset.eq Phi(k)$ for every $k$ (with $Gamma_0$ the base context) and $#ptrackedx($cal(D)$, $L$, $Phi$, $Omega$)$, the caller
kill-step carry holds (the kill-steps, view kill-steps, reveals and outer forms of the outer bindings, at the
caller contexts, for the borrows tracked by $L$ and $Phi$, and the anchor carry below) and
$#ptrackedx($cal(D)$, $L$, $Phi$, $Omega'$)$ holds. The _anchor carry_ keeps, at every depth $k$ and for every
$F subset.eq L(k)$, the conjunction of two facts on the outer bindings $#ebinding($x$, $v$)$ of $Omega^((k + 1))$,
with $G = F union #kw("reach")_Omega (F)$ (the lifetimes reached from $F$ along the anchor pairs of $Omega$):
$#kw("lifetimes") thin (#tobc($v$)) union #kw("init") thin (v) subset.eq G$, and the peeled root $#ppeel($v$)$ satisfies the
two clauses of $#kw("outer_anchor")$ against $G$. At a return the callee body's carry at depth $1$ for
$F = Gamma.#kw("frozen")$ gives $#kw("outer_anchor")$ of the caller's frames below the caller (seeded at the
call from the caller's $#kw("outer_frozen")$ and $#kw("outer_anchor")$). An End carries it for the families
$L(k) subset.eq Gamma.#kw("frozen")$ only (a lifetime of $L(k)$ that dies in the End could be the lifetime
a give-back below an outer anchor asks): each runtime step keeps the per-root form of
$#kw("outer_anchor")$ from the binding index of depth $k$ on, using the run's own per-root form (with the
clause that no bare-write site lies at a structural path of a fake loan below an anchor) threaded along
the run. Every other step keeps it binding by binding: a rewritten outer root gains no lifetime in its BC
view or initial lifetimes, and its peel keeps the per-root form. The switch expansion and the initial-view
preparation change only stored types and conditionals the peel removes (the peel's skeleton is kept), the
cyclic preparation is a spine-fixed cyclic representation change, and the writes of the exit (below a
content container other than an activated loan) and of WRAP-V (a VML whose anchor lifetime is in the
root's BC view) write a node with no visible child. A function body's outcome carries the caller's live lifetimes; at the top level every $Phi(k)$ is the
frozen set, so nothing is tracked. At a call, $Phi(0)$ is the set of the caller's live lifetimes that are frozen,
or carried by a hard head or as the view of an MB of the caller's environment. The body's family is the
caller's live set at every depth, and the body's carry at its entry is assumed nowhere: at depth $0$ no
tracked lifetime is carried by a hard head or an MB view of the caller's environment (the evaluation of the
arguments keeps this); below the caller's frame, the caller-frozen lifetimes are tracked as in the caller's
own carry, one frame down; and the caller's live lifetimes that are not frozen are members of the caller,
so an MB of the frames below the caller that carries one is not exposed, by the caller's
$#pouterunexposed($cal(D)$, $Gamma$, $Omega$)$. That conjunct is the instance of the carried fact, in its
exposure form, at the exempt sets $Phi(k) = Gamma.#kw("frozen")$ (with the lifetimes reached from them):
a body's carry at exempt sets $Phi(k) subset.eq Gamma.#kw("frozen")$ gives it at every state of the body,
and at a return the caller's conjunct is rebuilt from the body's carry at depth $1$, as
$#kw("outer_anchor")$ is. The uncrossability is asked of
exposed MBs only: an End may give back, below the $bot$ of a caller's folded value, a folded value holding an MB
whose view is tracked and which is crossable relative to that value's own field type. The slot of a given-back
value is landed (as in $#ploanslanded($cal(D)$, $Gamma$, $Omega$)$, by a disjunct other than the hiding one), so
such an arrival is not exposed. The same holds for the two End rules that create an MB at the path of a
reserved borrow (ReorgEnd-ReservedBorrow-Activate, ReorgEnd-CyclicReservedBorrow): a cyclic reserved borrow,
or a reserved borrow whose initial lifetime dies, is a soft slot of the End, which in a caller frame is landed
(by a disjunct other than the hiding one) and so not exposed; neither is the new MB. The only readers of the fact are the walk's wraps, whose crossed MBs are exposed.

*Hides.* A BC Reorg-Fold or Reorg-Forget-MutableBorrow that hides the lifetimes $#ov($gamma$)$ is
simulated by reorganizations of the current frame that keep the BC view, followed by the #llbca rule.
They pin the visible dead MBs whose initial lifetime is in $#ov($gamma$)$ or reached from it along the fold
anchors (Reorg-PinDeadMutableBorrow), then, for Reorg-Fold, run a pass over the MBs at positions BC does
not see that are pinnable for such an initial lifetime and lie outside the value to fold: a dead one is
pinned, a live one is first made dead (its view lowered) and pinned, or, in a $bot$ region, wrapped
below a $bot$. These steps keep $#kw("sim_inv")$ and the BC view. A $bot$ region is read at the $bot$ of
the declared field type of an unanchored folded ADT value above the MB; below the wrapped node, the path
to the MB follows the recursion of forgettability (boxes, constructed fields, MBs, fake mutable and
shared loans) to the MB itself or to a folded ADT value, and continues from there along the pin path. In
the current frame, when the typing of the field of a folded value holding the MB, followed along the MB's
path (boxes, tuples, constructed fields, MBs, fake mutable and shared loans, conditionals, through the
loan rules on either side), reaches the MB at a mutable borrow type of dead lifetime that the MB is below
by Subtype-MutableBorrow-Dead-Right, the pass rewrites the MB into a dead MB retaining it, whose view is
that type: the field still re-checks, and the MB leaves the pass's count of open MBs. In a
frame below the current one, the pass only takes steps that keep the typing of every MB they cross: a
wrap below a $bot$ whose path crosses no MB of the field; a view lowering, or (where the field typing
relates the MB only by Subtype-MutableBorrow-Dead-Right) its rewriting into a dead MB, only when every MB
its path crosses inside the field has a good header (in every context above the current one where the
crossed MB's old content is typed at its promise, the new content is too) and, for a lowering, the
lowered MB itself does. Wrapping at an inner $bot$, or lowering the view of an MB whose promise names no
lifetime of its content while the promise of an MB above it does, would otherwise change the content
type below a live MB of the outer binding past that MB's promise, in an unkilled context. With these
conditions such a lowering or rewriting keeps every caller kill step, cover and outer form, whatever the
caller frames track and without P3: a good header keeps the crossed MB's content typed at its promise in
every context above the current one, in particular in every context killed at one of its lifetimes,
and the lowered MB's own good header gives it its full typing. The pass also
wraps below a $bot$ a node holding the MB at a path of a field of a folded value that crosses only
boxes, tuples, MBs, constructed fields, fake mutable and shared loans and conditionals (no node
with a hard initial lifetime strictly above the wrapped one, so no reserved loan) and no MB of the
field, when the new field is still a subtype of the declared field type, even if the $bot$ is
not in the declared field type itself but is read through the type arguments of a constructed ADT
value inside the field or behind a type-level loan layer (a $bot$ below a shared loan of the field is
wrapped below that loan); in any frame. Since such a wrap crosses no MB, every caller kill step,
cover and outer form is kept. The exit of an End takes the same wrap, of a node without hard initial
lifetime reached from the field along boxes, tuples and constructed fields (crossing no MB), when the
declared field type has a $bot$ at that node: at any folded value on the pin path of a hidden unprotected
MB, the innermost one or one enclosing it, whatever the path from the wrapped node down to the MB (it may
cross other folded values and MBs, which the wrap leaves untouched). When the $bot$ is read only through a folded inner value whose header
has none, the pass first raises the headers of the nested folded values on the way (outermost
first; a raise rewrites a header within the declared variances to a header between the old one and
the one the crossing walk of the enclosing field type assigns, not necessarily the latter, crosses no
MB, keeps the forgettability of the forgettable values above it and makes no path newly deep below
$bot$ lose that property), then wraps, at the position the raised header types (or at any position
of the search below, whose crossed MBs keep their promises); a raise keeps the measure of the pass,
so the raises and the wrap are one step of it. A raise is not asked to make no exposed MB newly
crossable by a wrap: a raise that types the leaf may fail that (the leaf may lie below an MB of the
raised value, which the new header then makes crossable; this happens when a callee hides a
lifetime of a value whose caller's inner header was not raised far enough). It is asked only that no
exposed MB that a caller frame tracks becomes crossable, which is what keeps P3; an MB that no
caller frame tracks may become crossable, and since no path becomes newly deep below $bot$, a
tracked MB that is not exposed stays so. The walk that follows the
phase of an End raises the folded values on the way to its leaf in the same way: to a header
between the old one and the assigned one, keeping every landing walk of the raised value (no path
of it newly deep below $bot$ loses that property, so a buried MB stays buried); it is not asked
the condition on tracked MBs either. Raising exactly to the assigned header
could un-bury an MB of a caller frame. In a frame below the current one, a wrap below
a $bot$ of the declared field type may also cross MBs of the field when its path crosses only boxes,
tuples, MBs and conditionals and every crossed MB is exposed (neither deep below a $bot$ nor in
activated content) and either has a good header or has its initial lifetime and view frozen (then
nothing stored is owed at it). The caller kill steps of such a wrap are kept because no exposed MB
that a wrap of its own fold crosses is tracked: the wrap relies on P3 at the state where it is taken,
which the pass keeps from its start; at depth P3 rests on the still open entry case of a call. A
frozen crossed MB alone is not enough: an MB of a lower frame whose lifetime is frozen for the
current frame may be tracked for an intermediate one. Inside a folded value that is not visible up to
folded values (it lies in activated content), the pass also wraps below the $bot$ of the folded value's
own field type when every MB the path crosses is live, has a non-hidden initial lifetime and keeps the
typing of its content in the two contexts killed at its lifetimes: its unkilled typing is owed nowhere
there, neither by the stored facts nor by the caller kill steps (which, for a live MB not inside a
folded value visible up to folded values, ask only those two killed contexts), so the wrap needs no
condition on whether the crossed MBs are frozen or tracked. When the folded value lies below a $bot$
of the stored type of an enclosing activated reserved node, these two killed typings are not a
condition either: the activated node's content re-checks against its stored type, so the folded
value is forgettable at the $bot$; a forgettable ADT type has every MB type read along a structural
path of its field types typed in the context killed at that MB's lifetime, so each crossed MB that
is live, has a non-hidden initial lifetime and is related to the field type by the congruence keeps
the typing of its new content in the two contexts killed at its lifetimes. Inside the content of an activated reserved
node on the pin path, in any frame, the pass may also rewrite a node of a loan spine of the content
that holds the MB into a dead borrow keeping it as its retained value (Subtype-MutableBorrow-Dead-Right
or Subtype-SharedBorrow-Dead-Right), when the content still re-checks against the node's stored type,
no node of the path, the rewritten one included, has a hard initial lifetime, and every MB the path
crosses keeps the typing of its content in every context killed at one of its lifetimes. This is the
same step as the exit of an End taking that rewrite, and it keeps the caller kill steps, covers and
outer forms for the same reason; it removes the MB from the pass's count of open MBs without changing
the count of reserved loans; the MBs below the dead borrow sit one step deeper and stay invisible, so
their stored forms are the source's. Finally, in any frame, the pass searches the positions along the
MB's path inside the field of a folded value: it wraps below a $bot$ any node at a path of the field
that crosses only boxes, tuples, MBs and constructed fields, from which the path to the MB (or to a
folded value above it) follows the recursion of forgettability, when the node is forgettable, the new
field is still a subtype of the declared field type, and every MB the path crosses keeps the typing of
its content at its promise in every context; the field type need not have a $bot$ at that node. Such a
wrap loses no form of a crossed MB, so every stored fact and every caller kill step, cover and outer form
is kept whatever the caller frames track. It is needed when a caller raises a folded value's header
after its last hide: the header's $bot$ then lies above the $bot$ of the promise of an MB of the field,
and the wrap at the header's $bot$ loses that MB's typing in every context, while the wrap one node
lower, at the promise's $bot$, keeps it. The other cases (every wrap crosses a buried
or a non-frozen bad-header MB and no node along the path passes the search, or an MB in activated
content that does not keep its two killed typings; the $bot$ is read only through a
reservation or a conditional type; or the lowering is possible only across a bad header) are open.

We write $#pconext($Gamma_"bc"$, $Gamma_l$)$ when $Gamma_l$ conservatively extends $Gamma_"bc"$,
and $#pupisolated($Gamma_"bc"$, $Gamma_l$, $Omega$)$ when the upward hidden constraints of $Omega$
do not reach any live lifetime of $Gamma_"bc"$ in $Gamma_l$:
$
  #pconext($Gamma_"bc"$, $Gamma_l$) ::=
    & Gamma_"bc".#kw("live") subset.eq Gamma_l.#kw("live")
      and Gamma_"bc".#kw("frozen") = Gamma_l.#kw("frozen") inter Gamma_"bc".#kw("live") \
    & and (forall alpha in Gamma_l.#kw("frozen"). thin forall beta in Gamma_"bc".#kw("live"). thin
      #jlftle($Gamma_l$, $alpha$, $beta$) arrow.r.double
      exists delta in Gamma_"bc".#kw("frozen"). thin #jlftle($Gamma_"bc"$, $delta$, $beta$)) \
    & and (forall alpha thin beta. thin
      alpha in.not Gamma_l.#kw("live") without Gamma_"bc".#kw("live") arrow.r.double
      beta in.not Gamma_l.#kw("live") without Gamma_"bc".#kw("live") arrow.r.double
      (#jlftle($Gamma_"bc"$, $alpha$, $beta$) arrow.l.r.double #jlftle($Gamma_l$, $alpha$, $beta$))) \
  #pupisolated($Gamma_"bc"$, $Gamma_l$, $Omega$) ::=
    & forall (eta <= alpha) in #eup($Omega$). thin forall beta in Gamma_"bc".#kw("live"). thin
      not (#jlftle($Gamma_l$, $alpha$, $beta$)).
$

We write
$nu(s)$ (resp. $nu(b)$) for the application of a substitution $nu$ over symbolic
identifiers to a statement (resp. a block), and $#symbof($s$)$ (resp. $#symbof($b$)$)
for the set of symbolic identifiers occurring in it. An #llbca outcome simulates a BC outcome set $#kw("Out")$ when:
$
  #kw("out_sim")_(cal(D), Delta)(#kw("Out"), #oabort) &::= #kw("true") \
  #kw("out_sim")_(cal(D), Delta)(#kw("Out"), #ooutoffuel) &::= #kw("true") \
  #kw("out_sim")_(cal(D), Delta)(#kw("Out"), #ostate($r$, $Gamma'_l$, $Omega'$)) &::=
    #kw("sim_inv") (cal(D), Delta, Gamma'_l, Omega') and \
  & quad exists Gamma'_"bc" thin sigma'. thin #pconext($Gamma'_"bc"$, $Gamma'_l$)
    and Gamma'_l.#kw("frozen") = Gamma'_"bc".#kw("frozen") \
  & quad quad and #pupisolated($Gamma'_"bc"$, $Gamma'_l$, $Omega'$)
    and #jallvalid($Gamma'_"bc"$, $#tobc($Omega'$, sigma: $sigma'$)$) \
  & quad quad and #kw("injective") thin sigma'
    and #ostate($r$, $Gamma'_"bc"$, $#tobc($Omega'$, sigma: $sigma'$)$) in #kw("Out")
$

*Theorem (statement simulation).*
Given a well-formed declaration context $cal(D)$ such that $#jdeclsborrowcheck($cal(D)$)$:
$
  forall Delta, Gamma_"bc", Gamma_l, n, Omega, s. thin
  #pconext($Gamma_"bc"$, $Gamma_l$) arrow.r.double
  Gamma_l.#kw("frozen") = Gamma_"bc".#kw("frozen") arrow.r.double \
  #pupisolated($Gamma_"bc"$, $Gamma_l$, $Omega$) arrow.r.double
  #symbof($s$) = emptyset arrow.r.double
  forall nu. thin #kw("injective") thin nu arrow.r.double \
  #jallvalid($Gamma_"bc"$, $#tobc($Omega$, sigma: $nu$)$) arrow.r.double
  #kw("sim_inv") (cal(D), Delta, Gamma_l, Omega) arrow.r.double \
  forall #kw("Out"). thin
  #jevalstmt($cal(D)$, $#tobc($Delta$)$, $Gamma_"bc"$, $#tobc($Omega$, sigma: $nu$)$,
    $nu(s)$, $#kw("Out")$) arrow.r.double \
  exists o. thin
    #jevalstmtfuel($cal(D)$, $Delta$, $Gamma_l$, $Omega$, $n$, $s$, $o$) and
    #kw("out_sim")_(cal(D), Delta)(#kw("Out"), o).
$

*Theorem (block simulation).*
Given a well-formed declaration context $cal(D)$ such that $#jdeclsborrowcheck($cal(D)$)$:
$
  forall Delta, Gamma_"bc", Gamma_l, n, Omega, b. thin
  #pconext($Gamma_"bc"$, $Gamma_l$) arrow.r.double
  Gamma_l.#kw("frozen") = Gamma_"bc".#kw("frozen") arrow.r.double \
  #pupisolated($Gamma_"bc"$, $Gamma_l$, $Omega$) arrow.r.double
  #symbof($b$) = emptyset arrow.r.double
  forall nu. thin #kw("injective") thin nu arrow.r.double \
  #jallvalid($Gamma_"bc"$, $#tobc($Omega$, sigma: $nu$)$) arrow.r.double
  #kw("sim_inv") (cal(D), Delta, Gamma_l, Omega) arrow.r.double \
  forall #kw("Out"). thin
  #jevalblock($cal(D)$, $#tobc($Delta$)$, $Gamma_"bc"$, $#tobc($Omega$, sigma: $nu$)$,
    $nu(b)$, $#kw("Out")$) arrow.r.double \
  exists o. thin
    #jevalblockfuel($cal(D)$, $Delta$, $Gamma_l$, $Omega$, $n$, $b$, $o$) and
    #kw("out_sim")_(cal(D), Delta)(#kw("Out"), o).
$
