#import "../helpers.typ": *

#let xs(g, a, m, t1, t2) = jxsubtype($cal(D)$, $#tobc($Delta$)$, g, a, m, t1, t2)
#let xf(g, al, a, i, t) = jxforget($cal(D)$, $#tobc($Delta$)$, g, al, a, i, t)
#let st(g, m, v, t) = jsharedtypem($cal(D)$, $Delta$, g, m, v, t)
#let fv(g, al, a, y, u, i, v) = jforgetvyu($cal(D)$, $Delta$, g, al, a, y, u, i, v)
#let fvy(g, al, a, y, i, v) = jforgetvy($cal(D)$, $Delta$, g, al, a, y, i, v)
#let pn(g, a, m, t1, t2) = ppin($cal(D)$, $Delta$, g, a, m, t1, t2)
#let ex(g) = $#g.#kw("exists")$
#let cs(g) = $#g.#kw("consumed")$
#let cf(g, al, a, y, i, t) = $#box[#raw("chain_forget")$(cal(D), Delta, #g, #al, #a, #y, #i, #t)$]$
#let ch(g, y, a, m, t1, t2) = pxchain($cal(D)$, $Delta$, g, y, a, m, t1, t2)
#let ht(g, a, y, u, v, t) = jhastypey($cal(D)$, $Delta$, g, a, y, u, v, t)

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
    & #avdmb($alpha^?$, $tau_("promise",0)$, $tau_"promise"$, $tau_("cur",0)$, $tau_"cur"$, $#ov($eta$)$) && "dead mutable borrow" \
    & #avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $(#ov($tau_f^i$))$) && "cyclic mutable loan" \
    & #avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_("promise",0)$, $tau_"promise"$, $tau_("cur",0)$, $tau_"cur"$, $v_"cur"$) && "cyclic mutable borrow" \
    & #avvml($alpha_0$, $alpha$, $v$, $tau_f$, $(#ov($tau_f^i$))$) && "\"virtual\" mutable loan" \
    & #avfml($alpha^?$, $v$) && "fake mutable loan" \
    & #avsl($#kw("vis")$, $ell$, $alpha^?$, $v$) && "shared loan" \
    & #avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$) && "shared borrow" \
    & #avdsb($alpha^?$, $tau_0$, $tau$) && "dead shared borrow" \
    & #avrb($#kw("res")$, $ell$, $alpha_0$, $alpha$, $tau_p$, $tau_s$,
        $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$) && "reserved borrow" \
    & #avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)
      && "activated reserved-borrow" \
    & #avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$) && "cyclic reserved borrow" \
    & #avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
        $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$) && "reserved loan" \
    & #avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$, $#ov($eta$)$)
      && "activated reserved-loan" \
    & #avgh($v$, $#ov($eta$)$) && "ghost holder of hidden lifetimes" \
    & #avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)
      && "cyclic reserved loan" \
    & #avbox($v$) && "box" \
    & #avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon$)$, $#ov($eta$)$) && "ADT (or constructor application)" \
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
(well-formed values satisfy
$#pn($Gamma$, $emptyset$, $#msharedstrict$, $tau_(i,0)$, $tau$)$). We overload $#symbof($v$)$ to collect symbolic identifiers
in #llbca values. We show an excerpt of the rules here:
$
  #symbof($#avlit($#pnone$, $v_"lit"$)$) &::= emptyset \
  #symbof($#avlit($#psome($(s, #kw("vis"))$)$, $v_"lit"$)$) &::= {s} \
  #symbof($#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$)
    &::= {s} union #symbof($v$) union #symbof($tau_(i,0)$) union #symbof($tau$).
$
The operation otherwise recurses structurally, taking unions over lists and
optional values. It ignores bottom type annotations and unfolded-constructor
type arguments, but still visits their concrete payloads.

An ADT value #avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon$)$, $#ov($eta$)$) carries:
- $Tau$: the type identifier, and $n$: the constructor index;
- $#kw("cons")$: a boolean recording whether the value must be seen in BC as a
  folded ADT or as an unfolded constructor application;
- $#ov($alpha^?$)^? ::= #pnone | #psome($#ov($alpha^?$)$)$: an optional list of optional lifetime arguments;
- $#ov($eta$)$: the *hidden lifetimes* of the value, which instantiate the existential
  lifetimes of the constructor ($#dconsexists($T_d$, $n$)$) and are invisible to BC
  (@sec-llbca-lifetime-contexts); it is empty when these lifetimes are visible to BC;
- $#ov($tau$)$: type arguments, used only for layout when $#kw("cons")$ is true;
- $#ov($upsilon$)$: the field values.

Well-formed ADT values whose $#kw("cons")$ is false satisfy $#ov($alpha^?$)^? = #psome($#ov($alpha^?$)$)$,
$#ov($eta$).#kw("length") = #dconsexists($T_d$, $n$).#kw("length")$ and, for every $k$,
$#phas_type($cal(D)$, $Delta$, $Gamma$, $Alpha$, $upsilon_k$, $tau_k$)$ ($Alpha$: the enclosing shared loans, as in the local well-formedness) where
$#ov($tau_k$) = #dfieldtypes($T_d$, $n$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($eta$)$)$
($#dlookup($cal(D)$, $Tau$) = T_d$).
Well-formed ADT values whose $#kw("cons")$ is true satisfy $#ov($eta$) = []$ or
$#ov($eta$).#kw("length") = #dconsexists($T_d$, $n$).#kw("length")$.

Mutable and virtual mutable loans store a base future type followed by the
successive future-type snapshots produced by subtyping. The snapshots form a
subtype sequence:
$
  #psubtype_sequence($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau$, $[]$) &::= top \
  #psubtype_sequence($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau$, $tau' :: tau_s$)
    &::= #xs($#lxseal($Gamma$)$, $Alpha$, $#mregular$, $tau$, $tau'$)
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
unchanged by subtyping. Well-formed values satisfy
$#xs($#lxext($Gamma$)$, $emptyset$, $#mregular$, $tau_p$, $tau_(p,0)$)$
(resp. $#xs($#lxext($Gamma$)$, $emptyset$, $#mregular$, $tau_f$, $tau_(f,0)$)$).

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
mutable borrow $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#ov($eta$)$)$ retains its
optional lifetime and exact BC promise/current types, together with pinned
initial promise/current views $tau_(p,0)$ and $tau_(c,0)$, unchanged by subtyping;
cyclic mutable borrows carry the same pins. The *retained list* $#ov($eta$)$ of a dead mutable
borrow (and of an activated reserved loan) records the hidden lifetimes of the value it dropped,
whose BC image is its current type $tau_c$; retained lists are not hidden lists of ADT values.
The ghost holder $#avgh($v$, $#ov($eta$)$)$ is the value $v$ with a retained list $#ov($eta$)$: the hidden
lifetimes of values dropped at this place while BC's view of the place was kept. It is invisible
to BC and never removed.
A dead shared borrow
$#avdsb($alpha^?$, $tau_0$, $tau$)$ similarly retains its optional lifetime and
exact BC type, together with a pinned initial view $tau_0$. Well-formed values
satisfy $#xs($#lxext($Gamma$)$, $emptyset$, $#mregular$, $tau_p$, $tau_(p,0)$)$ and
$#pn($Gamma$, $emptyset$, $#msharedstrict$, $tau_(c,0)$, $tau_c$)$
and the lifetime of the borrow is dead
(DMB, CMB: the current type may have been folded or unfolded by Reorg-Subtype-Exists), and
$#xs($#lxext($Gamma$)$, $emptyset$, $#mregular$, $#tshrb($alpha_0$, $tau_0$)$, $#tshrb($alpha^?$, $tau$)$)$ and $Gamma tack.r alpha^? <= alpha_0$ (SB), and
$#xs($#lxext($Gamma$)$, $emptyset$, $#mregular$, $#tshrb($alpha^?$, $tau_0$)$, $#tshrb($alpha^?$, $tau$)$)$ and $Gamma tack.r #ldead($alpha^?$)$ (DSB).

*Function pointers:*
A function pointer $#avfnptr($f$, $#ov($tau_j$)$, $tau_"fn"$, $tau_("fn",0)$)$ stores the
function $f$, its type arguments, its visible type $tau_"fn"$ (the BC type,
which may bind lifetimes) and its pinned initial visible type $tau_("fn",0)$, which
subtyping does not change and on which the shared views of the pointer are anchored
(as the initial view $tau_0$ of a shared borrow). The lifetime parameters of $f$ are
chosen when calling the pointer, so the value does not store lifetime arguments. We
maintain that $tau_"fn"$ is a function-pointer type, that
$#xs($#lxext($Gamma$)$, $emptyset$, $#msharedstrict$, $tau_("fn",0)$, $tau_"fn"$)$, and that
$tau_("fn",0)$ is a shared supertype of the signature of $f$ instantiated with some lifetimes
$#ov($kappa^?$)$ (free or $emptyset$ once ended), the fresh lifetimes $#ov($beta$)$ being
bound by $tau_("fn",0)$:
$exists #ov($beta$) #ov($kappa^?$). thin
#pfreshv($n$, $#ov($beta$)$, $#plfts($Gamma$) union #plfts($#ov($tau_j$)$)$) and
#ov($kappa^?$).#kw("length") = #dfield($f_d$, "lifetimes").#kw("length") and
cal(D), #tobc($Delta$), Gamma tack.r
#tfnsig($cal(D)$, $f$, $#ov($beta$)$, $#ov($kappa^?$)$, $#ov($tau_j$)$) ssubtype tau_("fn",0)$
where $tau_("fn",0) = #tfnptr($n$, $C_0$, $#ov($tau_k$)$, $tau$)$, and that this signature and the type
arguments $#ov($tau_j$)$ have valid lifetimes ($#jallvalid($Gamma$, $dot$)$: live, or $emptyset$ once ended). We also maintain:
$
& #dlookup($cal(D)$, $f$) = f_d and #ov($tau_j$).#kw("length") = #dfield($f_d$, "typeVars").#kw("length")
  and #pwellformed($cal(D)$, $#tobc($Delta$)$, $tau_"fn"$) \
& and (forall j. thin #pwellformed($cal(D)$, $#tobc($Delta$)$, $tau_j$))
  and (forall j. thin #symbof($tau_j$) = emptyset) \
& and (forall j. thin #dat($f_d$, "move", $j$) arrow.r.double #pmoveable($cal(D)$, $#tobc($Delta$)$, $tau_j$)) \
& and (forall j. thin #dat($f_d$, "forget", $j$) arrow.r.double exists #ov($beta'$). thin
  #pfreshv($n$, $#ov($beta'$)$, $#plfts($Gamma$) union #plfts($tau_("fn",0)$) union #plfts($#ov($tau_j$)$)$) \
& quad and #jforgetbc($cal(D)$, $#tobc($Delta$)$, $#lextend($Gamma$, $#ov($beta'$)$, $#topen($#ov($beta'$)$, $C_0$)$)$,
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
$Gamma' = #lextend($Gamma$, $#ov($beta'$)$, $#topen($#ov($beta'$)$, $C_0$)$)$,
$tau'_j$ is well formed, and $tau'_j$ satisfies the move and forget clauses of $f$ for $j$, as
BC's _Eval-Call_ requires for a call of $f$ at these type arguments, the forget clause being
checked under $Gamma'_gamma$, which adds $gamma$ to $Gamma'$ below every live lifetime of
$Gamma'$. The dead lifetimes of the type argument in $Gamma'$ (in particular $emptyset$) are
replaced with $gamma$, as in _Eval-CallPtr-Body-Return_: a lifetime killed by the constraints
$C_0$ is thus treated as it will be once it has ended. At a call, the extension kills none of
the lifetimes occurring in the type arguments: they are live and the opened
constraints are satisfied by the live lifetime arguments of the call. $gamma$ is added after
the extension, so that $C_0$ cannot end it. Together, these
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
in the reserved loan). Well-formed CRL values retain a forgettable value:
$#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha_c$, $#kw("true")$, $v_c$)$. Likewise, well-formed VML values
and RL values with $not #kw("res")$ keep their content forgettable under the set the content is checked under
($Alpha$, resp. $#plftfilter($Gamma$, $alpha_0$, $Alpha$)$, where $Alpha$ is the set of shared loans enclosing the value).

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
current frame to be frozen, except the lifetimes of hidden shared loans, the
sets $Alpha_c$ stored in cyclic values and the hidden lifetimes
(@sec-llbca-lifetime-contexts): this
way we make sure that reorganization leaves the BC view of the frame untouched
(this is our "framing rule"). Likewise, the payload $v$ of a type-variable value
$#avvar($a$, $v$)$ comes from the caller: the lifetimes of its loans and borrows are non-empty and
frozen or hidden ($#pvaluefrozen($Gamma$, $v$)$).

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

= Lifetime contexts <sec-llbca-lifetime-contexts>

An #llbca lifetime context $Gamma$ is a BC lifetime context together with a finite set
$#lhidden($Gamma$)$ of *hidden lifetimes*: the lifetimes hidden in folded constructors
(the hidden lists $#ov($eta$)$ of the ADT values), which are live but invisible to BC.
BC judgements and operations (lifetime comparisons, $#lkill($Gamma$, $Alpha$)$,
$#lextend($Gamma$, $#ov($beta$)$, $C$)$, subtyping, etc.) use the lifetime context of
$Gamma$, in which the hidden lifetimes are ordinary live lifetimes; $#lkill($Gamma$, $Alpha$)$ and
$#lextend($Gamma$, $#ov($beta$)$, $C$)$ keep the hidden lifetimes which are still live, and
we write $#lextendc($Gamma$, $C$)$ for $#lextend($Gamma$, $[]$, $C$)$.
For extended subtyping (BC, "Subtyping Extended with Self-Referential Types"), we write
$#lxtriple($Gamma$, $X$, $emptyset$)$ for the extended lifetime context built from the lifetime
context of $Gamma$, and $#lxext($Gamma$) = #lxtriple($Gamma$, $emptyset$, $emptyset$)$.
The *hidden constraints* are the constraints whose longer lifetime is hidden; they are
recorded when a value holding folded constructors is shared-borrowed, when a constructor is
unfolded through a shared borrow, or when their shorter lifetime is hidden:
$
  #lhconstraints($Gamma$) ::= {(alpha <= beta) in Gamma.#kw("constraints") | beta in #lhidden($Gamma$)}
$
BC sees the lifetime context without the hidden lifetimes and the constraints mentioning them:
$
  #tobc($Gamma$) ::= {& #kw("live") = Gamma.#kw("live") without #lhidden($Gamma$), thin
    #kw("frozen") = Gamma.#kw("frozen"), \
  & #kw("constraints") = {(alpha <= beta) in Gamma.#kw("constraints") |
    alpha in.not #lhidden($Gamma$) and beta in.not #lhidden($Gamma$)}}
$
The inclusion $#jlftctxle($Gamma$, $Gamma'$)$ of #llbca lifetime contexts is the BC inclusion of
their lifetime contexts with $#lhidden($Gamma$) = #lhidden($Gamma'$)$.
After a call, the caller takes over the hidden lifetimes of the callee, and its hidden constraints
whose shorter lifetime is still live (the callee-local ones are dropped):
$
  #lwithhidden($Gamma$, $Gamma'$) ::= {& #kw("live") = L, thin
    #kw("frozen") = Gamma.#kw("frozen"), thin #kw("hidden") = #lhidden($Gamma'$), \
  & #kw("constraints") = #tobc($Gamma$).#kw("constraints") union
    {(alpha <= beta) in #lhconstraints($Gamma'$) | alpha in L}} \
  #text[where] quad L = & (Gamma.#kw("live") without #lhidden($Gamma$)) union #lhidden($Gamma'$)
$

We write $#phiddenadt($v$)$ for the union of the hidden lists of the ADT values occurring in $v$
(including inside retained values), and $#phiddenof($v$)$ for the multiset
$#phiddenadt($v$) union.plus #pretained($v$)$, where $#pretained($v$)$ is the multiset sum of
the retained lists of the DMB, ARL and GH values occurring in $v$: a lifetime may thus be bound once as
an ADT hidden lifetime and once per retained occurrence. A retained list built from
$#phiddenof($v$)$ enumerates it with multiplicities, and a list $#ov($eta$)$ used as a multiset stands
for the multiset of its elements. We lift both to environments (all frames, named and anonymous
bindings).
The hidden lifetimes are *well formed* in $Gamma$ and $Omega$, written
$#phiddenwf($cal(D)$, $Gamma$, $Omega$)$, if:
- every ADT value #avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon$)$, $#ov($eta$)$)
  of $Omega$ satisfies $#dlookup($cal(D)$, $Tau$) = T_d$ and either
  $#ov($eta$).#kw("length") = #dconsexists($T_d$, $n$).#kw("length")$, or $#ov($eta$) = []$ and
  $#kw("cons")$ is true;
- the lifetimes of the hidden lists of the ADT values of $Omega$ are pairwise distinct
  (within a list and between lists), and $#phiddenof($Omega$) subset.eq #lhidden($Gamma$)$ (as sets): the
  retained lists of DMB, ARL and GH values hold hidden lifetimes too, possibly repeated (the other
  hidden lifetimes were hidden only in BC types);
- the hidden lifetimes only occur where BC does not see them: for every named binding
  $x |-> w$ of $Omega$, in every frame,
  $#plftsnl($#tobc($w$)$) inter #lhidden($Gamma$) = emptyset$ (in particular, they may occur in
  anonymous bindings, in the fields of folded ADT values, in initial lifetimes and pinned
  views, and in layout annotations);
- the lifetimes of the reserved borrows are hidden only together with their initial reservation
  lifetime: for every reserved borrow
  $#avrb($#kw("res")$, $ell$, $alpha_0$, $alpha$, $tau_p$, $tau_s$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$)$
  of $Omega$ (in every frame, in named and anonymous bindings):
  - $Gamma tack.r alpha_0 <= alpha$, and $alpha in #lhidden($Gamma$) arrow.r.double alpha = alpha_0$;
  - $beta^? in #lhidden($Gamma$) arrow.r.double beta^? = alpha_0$, and
    $Gamma tack.r #ldead($beta^?$)$ or $Gamma tack.r alpha_0 <= beta^?$ or
    $exists gamma in #tobc($Gamma$).#kw("live"). thin gamma != beta^? and Gamma tack.r alpha_0 <= gamma and Gamma tack.r beta^? <= gamma$
  (so Reorg-Subtype-Exists cannot hide $alpha$ or $beta^?$ without hiding $alpha_0$). This conjunct is preserved by the
  steps the simulation takes, not by every #llbca step: Reorg-Subtype moving $alpha$ or $beta^?$ to a hidden lifetime
  other than $alpha_0$ (in an anonymous binding or at a typed hidden position), or Rv-ReservedBorrow with a hidden
  $beta != alpha$, would break it.
- every view stored for a content respects the previous conjunct, since the ReorgEnd rules and the
  `-Left` subtyping rules restore these contents along their views: for every content $v_c$ and view $tau_v$ such that
  - $#jread($Omega$, $\_$, $#avvml($\_$, $\_$, $v_c$, $tau_f$, $tau_s$)$)$ and
    $tau_v in tau_f :: tau_s$;
  - $#jread($Omega$, $\_$, $#avml($\_$, $ell$, $\_$, $\_$, $tau_f$, $tau_s$)$)$,
    $#jread($Omega$, $\_$, $#avmb($ell$, $\_$, $\_$, $\_$, $\_$, $v_c$)$)$ and
    $tau_v in tau_f :: tau_s$;
  - $#jread($Omega$, $\_$, $#avcml($\_$, $ell$, $\_$, $\_$, $tau_f$, $tau_s$)$)$,
    $#jread($Omega$, $\_$, $#avcmb($ell$, $\_$, $\_$, $\_$, $\_$, $\_$, $\_$, $v_c$)$)$ and
    $tau_v in tau_f :: tau_s$;
  - $#jread($Omega$, $\_$, $#avrl($\_$, $ell$, $\_$, $\_$, $\_$, $v_c$, $\_$, $\_$, $\_$, $tau_f$, $tau_s$)$)$ and either
    $tau_v in tau_f :: tau_s$, or $#jread($Omega$, $\_$, $#avrb($\_$, $ell$, $\_$, $\_$, $tau_p$, $tau'_s$, $\_$, $\_$, $\_$, $\_$)$)$
    and $tau_v in tau_p :: tau'_s$;
  - $#jread($Omega$, $\_$, $#avcrl($\_$, $ell$, $\_$, $\_$, $\_$, $tau_f$, $tau_s$, $v_c$)$)$ and either
    $tau_v in tau_f :: tau_s$, or $#jread($Omega$, $\_$, $#avcrb($ell$, $\_$, $\_$, $\_$, $\_$, $\_$, $tau_p$, $tau'_s$)$)$
    and $tau_v in tau_p :: tau'_s$;
  - $#jread($Omega$, $\_$, $#avarb($\_$, $tau_p$, $beta^?$, $tau_f$, $v_c$)$)$ and
    $tau_v = #tmutb($beta^?$, $tau_f$, $tau_p$)$;
  and for all paths $Pi_v$ and $Pi_t$ that are equal once their $#ploan$ and $#pif$ steps are removed, with
  $#jreadty($v_c$, $Pi_v$, $#avrb($\_$, $\_$, $alpha_0$, $\_$, $\_$, $\_$, $\_$, $\_$, $\_$, $\_$)$)$ and
  $#jreadty($tau_v$, $Pi_t$, $tau_r$)$ (BC's type read, where $#pcycle$ also enters the current type of a mutable
  borrow type and $#pif$ either branch of a conditional type):
  - if $tau_r = #tresb($alpha'$, $\_$, $beta'^?$, $\_$)$, then $alpha_0$, $alpha'$ and $beta'^?$ satisfy the previous
    conjunct (in place of $alpha_0$, $alpha$ and $beta^?$);
  - if $tau_r = #tmutb($beta'^?$, $\_$, $\_$)$, then $alpha_0$ and $beta'^?$ satisfy the second item of the previous
    conjunct (in place of $alpha_0$ and $beta^?$).
  Like the previous conjunct, this one is preserved only by the steps the simulation takes (the views are BC types,
  related to the content's reserved borrows by Subtype-ReservedBorrow when they are appended).

The hidden constraints are *valid* in $Gamma$ and $Omega$, written
$#phcvalid($Gamma$, $Omega$)$, if for every $(lambda <= eta) in #lhconstraints($Gamma$)$, there
are $pi_l$, $#kw("vis")$, $ell$, $rho$, $v_l$, $n$, $P_0, ..., P_n$ and $v$ such that:
- $#jread($Omega$, $pi_l$, $#avsl($#kw("vis")$, $ell$, $rho$, $v_l$)$)$ with $Gamma tack.r lambda <= rho$,
  $eta$ belongs to the hidden list of the ADT value $v$, and $v$ lies logically below the shared loan:
  $#jreadty($v_0$, $P_0$, $w_1$)$, ..., $#jreadty($v_(n-1)$, $P_(n-1)$, $w_n$)$ and
  $#jreadty($v_n$, $P_n$, $v$)$ with $v_0 = v_l$, where each $w_i$ is a jump as in
  PlaceProj-CyclicMutableLoan and PlaceProj-CyclicReservedBorrow: either
  $w_i = #avcml($\_$, $ell_i$, $\_$, $\_$, $\_$, $\_$)$ and
  $#jread($Omega$, $\_$, $#avcmb($ell_i$, $\_$, $\_$, $\_$, $\_$, $\_$, $\_$, $v_i$)$)$, or
  $w_i = #avcrb($ell_i$, $\_$, $beta_i$, $\_$, $\_$, $\_$, $\_$, $\_$)$,
  $#jread($Omega$, $\_$, $#avcrl($\_$, $ell_i$, $\_$, $beta_i$, $\_$, $\_$, $\_$, $v_i$)$)$ and
  $Gamma tack.r lambda <= beta_i$ ($n >= 0$; the $P_i$ may enter other shared loans);
- $Gamma tack.r lambda <= alpha_0$ for every mutable borrow
  $#avmb($ell'$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v_c$)$ dereferenced by one of the $P_i$, and for
  every reserved loan $#avrl($#kw("res")$, $ell'$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
    $#kw("vis")'$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$ entered by one of the $P_i$.

The hidden constraints are *closed* in $Gamma$ and $Omega$, written $#pshcclosed($Gamma$, $Omega$)$,
if for every shared borrow $#jread($Omega$, $pi_b$, $#avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$)$
with $alpha_0 in.not #lhidden($Gamma$)$ and the shared loan $#jread($Omega$, $pi_l$, $#avsl($#kw("vis")$, $ell$, $rho$, $v_l$)$)$ with the
same identifier (also when the loan is reached through the content of a cyclic mutable borrow):
$
  forall (lambda <= eta) in #pshc($Gamma$, $#msharedexists($alpha_0$)$, $v_l$). thin
    Gamma tack.r lambda <= eta
$
Since $#pshc($Gamma$, $m$, $v$)$ depends on $Gamma$ through $#pcross($Gamma$, $m$, $alpha_0$)$
(@sec-llbca-rvalues), adding constraints may create new obligations. The rules that extend $Gamma$
outside a reorganization therefore close it; inside a reorganization, Reorg-AddHiddenConstraint and the
$C_H$ of Reorg-Subtype-Exists close it. Obligations may also arise without extending $Gamma$: when
ReorgEnd-MutableBorrow-Kill moves a value below a live shared loan, they are discharged by
Reorg-AddHiddenConstraint, and when Copy-SharedBorrow creates a shared borrow with a shorter initial
lifetime, Op-Copy requires them up front.

The sets $Alpha_c$ of the cyclic pairs are *covered* in $Gamma$ and $Omega$, written
$#pcyccovered($Gamma$, $Omega$)$, if every cyclic pair has an anchor set $Alpha_l$ such that
$
  forall gamma^? in Alpha_c. thin Gamma tack.r #ldead($gamma^?$) or gamma^? in Alpha_l
    or exists delta in Alpha_l. thin Gamma tack.r gamma^? <= delta and delta in #tobc($Gamma$).#kw("live"),
$
where (@sec-llbca-outer-shared-loans):
- for a cyclic mutable pair $#jread($Omega$, $pi_b$, $#avcmb($ell$, $Alpha_c$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$)$
  and $#jread($Omega$, $pi_l$, $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$)$, an anchor
  set is a set $Alpha_l$ with $#jread($Omega$, $pi_"src"$, $v_"src"$)$ and
  $#jouterloans($Gamma$, $Omega$, $emptyset$, $pi_"src"$, $v_"src"$, $P_"src"$, $Alpha_l$, $pi_l$)$;
- for a cyclic reserved pair $#jread($Omega$, $pi_l$, $#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$)$
  and $#jread($Omega$, $pi_b$, $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta_b^?$, $tau_(b,0)$, $tau_b$, $tau_p$, $tau'_s$)$)$,
  an anchor set is a set $Alpha_l = #plftfilter($Gamma$, $beta_0$, $Alpha_b$)$ with $#jread($Omega$, $pi_"src"$, $v_"src"$)$ and
  $#jouterloans($Gamma$, $Omega$, $emptyset$, $pi_"src"$, $v_"src"$, $P_"src"$, $Alpha_b$, $pi_b$)$.

The predicates $#phiddenwf($cal(D)$, $Gamma$, $Omega$)$, $#phcvalid($Gamma$, $Omega$)$,
$#pshcclosed($Gamma$, $Omega$)$ and $#pcyccovered($Gamma$, $Omega$)$ are conjuncts of the simulation invariant (@sec-llbca-bc-sim).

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

A DMB/DSB has no value-level child and cannot be entered; such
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
      $#jreadty($#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$, $#ov($eta$)$)$,
        $#ploan :: Pi$, $v$)$,
    ) $,
    $ #nrule(
      name: [Read-Ghost],
      $#jreadty($v$, $Pi$, $w$)$,
      $#jreadty($#avgh($v$, $#ov($eta$)$)$, $#ploan :: Pi$, $w$)$,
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
      $#jreadty($(#avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon_f$)$, $#ov($eta$)$))$, $.f :: Pi$, $v'$)$,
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
    grid.cell(x: 0, colspan: 2,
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
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Write-MutableBorrow],
      $#jwritety($v_"cur"$, $Pi$, $v_"new"$, $v'_"cur"$)$,
      $#jwritety(
        $(#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v_"cur"$))$,
        $* :: Pi$, $v_"new"$,
        $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v'_"cur"$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Write-CyclicMutableBorrow],
      $#jwritety($v_"cur"$, $Pi$, $v_"new"$, $v'_"cur"$)$,
      $#jwritety(
        $(#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_"cur"$))$,
        $#pcycle :: Pi$, $v_"new"$,
        $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v'_"cur"$)$)$,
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
      $#jwritety($#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$, $#ov($eta$)$)$,
        $#ploan :: Pi$, $v_"new"$,
        $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v'_l$, $#ov($eta$)$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Write-Ghost],
      $#jwritety($v$, $Pi$, $v_"new"$, $v'$)$,
      $#jwritety($#avgh($v$, $#ov($eta$)$)$, $#ploan :: Pi$, $v_"new"$,
        $#avgh($v'$, $#ov($eta$)$)$)$,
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
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Write-FieldTuple],
      $#jwritety($v_i$, $Pi$, $v_"new"$, $v'$)$,
      $#jwritety($(#ov($v_i$))$, $.i :: Pi$, $v_"new"$, $(v_0, ..., v', ..., v_m)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Write-FieldAdt],
      $#jwritety($upsilon_f$, $Pi$, $v_"new"$, $upsilon'$)$,
      $#jwritety($(#avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon_f$)$, $#ov($eta$)$))$, $.f :: Pi$, $v_"new"$,
        $(#avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$,
          $(upsilon_0, ..., upsilon', ..., upsilon_m)$, $#ov($eta$)$))$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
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
      $#jplaceval($Gamma$, $Omega$, $pi$, $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$,
        $P$, $k$, $w$, $pi'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Deref-Box],
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [*]$, $v$, $P$, $k$, $v'$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$, $(#avbox($v$))$,
        $* :: P$, $k$, $v'$, $pi'$)$,
    ) $,
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [PlaceProj-Deref-MutableBorrow],
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [*]$,
        $v_c$, $P$, $k$, $v'$, $pi'$)$,
      $k in {#kmut, #kimmut, #knoshrderef}$,
      $#jplaceval($Gamma$, $Omega$, $pi$,
        $(#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v_c$))$,
        $* :: P$, $k$, $v'$, $pi'$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [PlaceProj-Deref-MutableBorrow-DerefCapa],
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [*]$, $v_c$, $P$,
        $#kderef($gamma$)$, $v'$, $pi'$)$,
      $Gamma tack.r gamma <= alpha_0$,
      $#jplaceval($Gamma$, $Omega$, $pi$,
        $(#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v_c$))$,
        $* :: P$, $#kderef($gamma$)$, $v'$, $pi'$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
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
        $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$, $#ov($eta$)$)$,
        $P$, $k$, $v$, $pi'$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [PlaceProj-Enter-Ghost],
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [ploan]$,
        $v$, $P$, $k$, $w$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$, $#avgh($v$, $#ov($eta$)$)$,
        $P$, $k$, $w$, $pi'$)$,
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
          $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon_f$)$, $#ov($eta$)$))$,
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
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [OuterLoans-Deref-MutableBorrow],
      $#jouterloans($Gamma$, $Omega$, $#plftfilter($Gamma$, $alpha_0$, $Alpha$)$,
        $pi pconcat [*]$, $v$, $P$, $Alpha'$, $pi'$)$,
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi$,
        $(#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v$))$, $* :: P$,
        $Alpha'$, $pi'$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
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
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [OuterLoans-CyclicMutableLoan],
      $#jread($Omega$, $pi_b$, $#avcmb($ell$, $Alpha_c$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$)$,
      $#jouterloans($Gamma$, $Omega$, $Alpha_c$, $pi_b pconcat [pcycle]$, $v_c$, $P$,
        $Alpha'$, $pi'$)$,
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi$,
        $(#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$))$, $P$,
        $Alpha'$, $pi'$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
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
    $ #nrule(
      name: [OuterLoans-Enter-ActivatedReservedBorrow],
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi pconcat [ploan]$,
        $v_b$, $P$, $Alpha'$, $pi'$)$,
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi$,
        $#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)$,
        $P$, $Alpha'$, $pi'$)$,
    ) $,
    grid.cell(x: 0, colspan: 2,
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
        $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$, $#ov($eta$)$)$,
        $P$, $Alpha'$, $pi'$)$,
    ) $,
    $ #nrule(
      name: [OuterLoans-Enter-Ghost],
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi pconcat [ploan]$,
        $v$, $P$, $Alpha'$, $pi'$)$,
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi$, $#avgh($v$, $#ov($eta$)$)$,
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
          $#ov($upsilon_f$)$, $#ov($eta$)$))$, $.f :: P$, $Alpha'$, $pi'$)$,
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
    $ #tobc($(#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#ov($eta$)$))$) $,
      $::=$, $ #tmutb($alpha^?$, $tau_p$, $tau_c$) $,
    $ #tobc($(#avcml($#lltrue$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$))$) $,
      $::=$, $ #tmutl($alpha^?$, $#platest($tau_f$, $tau_s$)$) $,
    $ #tobc($(#avcml($#llfalse$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$))$) $,
      $::=$, $ #platest($tau_f$, $tau_s$) $,
    $ #tobc($(#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$))$) $,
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
    $ #tobc($(#avdsb($alpha^?$, $tau_0$, $tau$))$) $,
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
    $ #tobc($(#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$, $#ov($eta$)$))$) $,
      $::=$, $ #tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$) $,
    $ #tobc($(#avgh($v$, $#ov($eta$)$))$) $, $::=$, $ #tobc($v$) $,
    $ #tobc($(#avcrl($#lltrue$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$))$) $,
      $::=$, $ #tmutl($beta$, $#platest($tau_f$, $tau_s$)$) $,
    $ #tobc($(#avcrl($#llfalse$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$))$) $,
      $::=$, $ #platest($tau_f$, $tau_s$) $,
    $ #tobc($(#avbox($v$))$) $, $::=$, $ #tbox($#tobc($v$)$) $,
    $ #tobc($(#avadt($Tau$, $n$, $#lltrue$, $#ov($alpha^?$)^?$,
        $#ov($tau$)$, $#ov($upsilon_i$)$, $#ov($eta$)$))$) $,
      $::=$, $ #tcons($Tau$, $n$, $#ov($tau$)$, $#ov($#tobc($upsilon_i$)$)$) $,
    $ #tobc($(#avadt($Tau$, $n$, $#llfalse$, $(#psome($#ov($alpha^?$)$))$,
        $#ov($tau$)$, $#ov($upsilon$)$, $#ov($eta$)$))$) $,
      $::=$, $ #tadt($Tau$, $#ov($alpha^?$)$, $#ov($tau$)$) $,
    $ #tobc($(#avadt($Tau$, $n$, $#llfalse$, $#pnone$,
        $#ov($tau$)$, $#ov($upsilon$)$, $#ov($eta$)$))$) $,
      $::=$, $ #tadt($Tau$, $[]$, $#ov($tau$)$) $,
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

Sequences of values are converted pointwise.

*Definition (shared core view):*
$#psharedcore($v$)$ is the BC type giving the shared view of $v$ fixed when
its borrows were created: borrows use their initial lifetime and pinned initial
views, loans their initial lifetime and base future type, and wrappers that are
invisible to BC are transparent.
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
#psharedcore($#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#ov($eta$)$)$) &::=
  #tmutb($alpha^?$, $tau_(p,0)$, $tau_(c,0)$) \
#psharedcore($#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$) &::=
  #tmutb($alpha^?$, $tau_(p,0)$, $tau_(c,0)$) \
#psharedcore($#avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$) &::= #tshrb($alpha_0$, $tau_0$) \
#psharedcore($#avdsb($alpha^?$, $tau_0$, $tau$)$) &::= #tshrb($alpha^?$, $tau_0$) \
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
#psharedcore($#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v$, $#ov($eta$)$)$) &::= #psharedcore($v$) \
#psharedcore($#avgh($v$, $#ov($eta$)$)$) &::= #psharedcore($v$) \
#psharedcore($#avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon_i$)$, $#ov($eta$)$)$) &::=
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

*Definition (extended subtyping chain):*\
For an extended lifetime context $Gamma$ (an #llbca lifetime context $Gamma$ stands for
$#lxext($Gamma$)$) and a multiset of lifetimes $Y$ (a set is a multiset), a chain of extended subtyping steps, which together bind each lifetime at most as many
times as it occurs in $Y$ ($union.plus$ is the multiset sum and $subset.eq$ the multiset inclusion):
$
  & #pxchain($cal(D)$, $Delta$, $Gamma$, $Y$, $Alpha$, $m$, $tau_a$, $tau_b$) ::=
    exists n, (tau_i)_(0 <= i <= n), (X_i)_(1 <= i <= n). thin
    tau_0 = tau_a and tau_n = tau_b \
  & quad and union.plus.big_i X_i subset.eq Y
    and forall i. thin #xs($#lxwith($Gamma$, "exists", $#ex($Gamma$) union X_i$)$, $Alpha$, $m$, $tau_(i-1)$, $tau_i$).
$

The *pinned* relation $#pn($Gamma$, $Alpha$, $m$, $tau_a$, $tau_b$)$ is the reflexive-transitive closure of
the steps $#xs($#lxwith($Gamma$, "exists", $#ex($Gamma$) union X$)$, $Alpha$, $m'$, $tau$, $tau'$)$, for any set
$X$ (unrestricted binding: pinned views are type-level links through which no value is typed) and any mode $m'$
that is $m$ or, when $m = #msharedexists($rho^?$)$, is $#msharedexists($mu^?$)$ with $Gamma tack.r rho^? <= mu^?$
(a pinned step may have been taken through a longer view, as in SharedSubtype-Lower).

*Definition ((sub-)typing of an #llbca value as a BC type):*\
A typing binds hidden lifetimes positionally: a part of the value binds only lifetimes hidden in
its own subtree or left unused by its ancestors, never those of a sibling. The judgement
$#ht($Gamma$, $Alpha$, $Y$, $U$, $v$, $tau$)$ types $v$ with the budget $Y$ (a finite multiset),
which funds the hidden lifetimes of $v$, and the binding budget $U subset.eq Y$, the lifetimes the
derivation may bind, where
$Gamma$ is an extended lifetime context as in extended subtyping (with $#ex($Gamma$) = emptyset$, as $#phas_type($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v$, $tau$)$ uses $#lxext($Gamma$)$).
A typing binds a lifetime only where #llbca subtyping can bind it on the value itself:
HasType-Fold folds a constructor application with its own hidden list, in order (Subtype-Adt);
HasType-Tail binds lifetimes of the binding budget by a chain only at a dead mutable borrow or an activated
reserved loan, from the list it holds (Subtype-DeadMutableBorrow, Subtype-ActivatedReservedLoan);
HasType-CyclicMutableBorrow relates the current type of a cyclic mutable borrow to the type of
its content (Subtype-CyclicMutableBorrow); and HasType-Bot binds by a chain followed by forgettability, both within
the hidden lifetimes of the value (Subtype-Bot; forgettability is checked with nothing consumed). Tuples and constructor
applications split and fund the budgets as in Forgettable-Tuple and Forgettable-Adt, and, unlike them but as in
the split of extended subtyping, each component sees the binding budgets allotted to its siblings as
consumed (a sibling only needs to avoid what the others bind, not what merely funds them); a
multiset used as a set stands for its support, so a lifetime lying in the binding budgets of
two siblings is consumed for both. The fields of a constructor application see its list as consumed unless
HasType-Fold binds it. The other values (in particular the folded ADT
values) are typed by HasType-Exact, which uses the hidden
lifetimes $#pown($v$)$ held by the root of $v$ ($without$ is the multiset difference):
$
  #pown($#avadt($Tau$, $n$, $#lltrue$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon$)$, $#ov($eta$)$)$) &::= #ov($eta$) \
  #pown($#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#ov($eta$)$)$) &::= #ov($eta$) \
  #pown($#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$, $#ov($eta$)$)$) &::= #ov($eta$) \
  #pown($#avgh($v$, $#ov($eta$)$)$) &::= #ov($eta$) \
  #pown($#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$) &::= #phiddenof($v_c$) \
  #pown($v$) &::= [] quad "otherwise"
$
A cyclic mutable borrow holds the hidden lifetimes of its content $v_c$, as the dead mutable borrow
replacing it in ReorgEnd-CyclicMutableBorrow does: its image exposes $tau_c$, which may mention them.
HasType-Tail binds only at a value $v$ for which $#pbindable($v$)$ is defined (a dead mutable borrow or an
activated reserved loan, whose image does not depend on the values it contains), and only lifetimes of
$#pbindable($v$)$, the list that $v$ holds; $#pbindable($v$)$ is undefined at the other values, where
HasType-Tail binds nothing:
$
  #pbindable($#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#ov($eta$)$)$) &::= #ov($eta$) \
  #pbindable($#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$, $#ov($eta$)$)$) &::= #ov($eta$)
$
The typing of a value uses its hidden lifetimes as both budgets:
$
  #phas_type($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v$, $tau$) ::=
    #ht($Gamma$, $Alpha$, $#phiddenof($v$)$, $#phiddenof($v$)$, $v$, $tau$).
$

#[
  #show figure: set block(breakable: true)
  #figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [HasType-Exact],
      $#phiddenof($v$) without #pown($v$) subset.eq Y$,
      $#pnoforbidden($Gamma$, $#tobc($v$)$)$,
      $#ht($Gamma$, $Alpha$, $Y$, $U$, $v$, $#tobc($v$)$)$,
    ) $,
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [HasType-Tail],
      $#ht($Gamma$, $Alpha$, $Y_1$, $U_1$, $v$, $tau$)
        quad #ch($Gamma$, $Y_2$, $Alpha$, $#mregular$, $tau$, $tau'$)$,
      $Y_1 union.plus Y_2 subset.eq Y
        quad U_1 union.plus Y_2 subset.eq U
        quad U_1 subset.eq Y_1$,
      $Y_2 != emptyset arrow.r.double
        #pbindable($v$) "is defined and" U_1 union.plus Y_2 subset.eq #pbindable($v$)$,
      $Y_2 inter #cs($Gamma$) = emptyset
        quad #pnoforbidden($Gamma$, $tau'$)$,
      $#ht($Gamma$, $Alpha$, $Y$, $U$, $v$, $tau'$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [HasType-Tuple],
      $#ov($tau_i$).#kw("length") = #ov($v_i$).#kw("length")$,
      $union.plus.big_i Y_i subset.eq Y
        quad forall i. thin #phiddenof($v_i$) subset.eq Y_i
        quad union.plus.big_i U_i subset.eq U
        quad forall i. thin U_i subset.eq Y_i$,
      $forall i. quad #ht($#lxwith($Gamma$, "consumed", $#cs($Gamma$) union union.plus.big_(j != i) U_j$)$,
        $Alpha$, $Y_i$, $U_i$, $v_i$, $tau_i$)$,
      $#ht($Gamma$, $Alpha$, $Y$, $U$, $(#ov($v_i$))$, $(#ov($tau_i$))$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [HasType-Cons],
      $#ov($tau'_k$).#kw("length") = #ov($upsilon_k$).#kw("length")$,
      $union.plus.big_k Y_k subset.eq Y
        quad forall k. thin #phiddenof($upsilon_k$) subset.eq Y_k
        quad union.plus.big_k U_k subset.eq U
        quad forall k. thin U_k subset.eq Y_k$,
      $forall k. quad #ht($#lxwith($Gamma$, "consumed", $#cs($Gamma$) union {#ov($eta$)} union union.plus.big_(j != k) U_j$)$,
        $Alpha$, $Y_k$, $U_k$, $upsilon_k$, $tau'_k$)$,
      $#ht($Gamma$, $Alpha$, $Y$, $U$,
        $#avadt($Tau$, $n$, $#lltrue$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon_k$)$, $#ov($eta$)$)$,
        $#tcons($Tau$, $n$, $#ov($tau$)$, $#ov($tau'_k$)$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [HasType-Fold],
      $#dlookup($cal(D)$, $Tau$) = T_d
        quad n < #dfield($T_d$, "constructors").#kw("length")
        quad #ov($alpha'^?_i$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length")$,
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad forall j. thin #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $#ov($eta_l$).#kw("length") = #dconsexists($T_d$, $n$).#kw("length")
        quad #pnodup($#ov($eta_l$)$)
        quad {#ov($eta_l$)} inter #cs($Gamma$) = emptyset$,
      $forall i. thin alpha'^?_i in.not #lforbidden($Gamma$)
        quad forall j. thin #pnoforbidden($Gamma$, $tau'_j$)$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha'^?_i,
        #dat($T_d$, "typeVars", $j$) |-> tau'_j,
        #dconsexistsat($T_d$, $n$, $l$) |-> eta_l}$,
      $#ov($upsilon_k$).#kw("length") = #dcons($T_d$, $n$).#kw("fields").#kw("length")$,
      $#ov($eta_l$) union.plus union.plus.big_k Y_k subset.eq Y
        quad forall k. thin #phiddenof($upsilon_k$) subset.eq Y_k
        quad #ov($eta_l$) union.plus union.plus.big_k U_k subset.eq U
        quad forall k. thin U_k subset.eq Y_k$,
      ${#ov($eta_l$)} inter union.big_k U_k = emptyset$,
      $forall k. quad #ht($#lxwith($Gamma$, "consumed", $#cs($Gamma$) union union.plus.big_(j != k) U_j$)$,
        $Alpha$, $Y_k$, $U_k$, $upsilon_k$, $#tsubst($sigma$, dconsfield($T_d$, $n$, $k$))$)$,
      $#ht($Gamma$, $Alpha$, $Y$, $U$,
        $#avadt($Tau$, $n$, $#lltrue$, $#ov($alpha^?$)^?$, $#ov($tau_j$)$, $#ov($upsilon_k$)$, $#ov($eta_l$)$)$,
        $#tadt[$Tau$][$#ov($alpha'^?_i$)$][$#ov($tau'_j$)$]$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [HasType-MutableBorrow],
      $Gamma tack.r alpha^? >= beta^? quad alpha^?, beta^? in.not #lforbidden($Gamma$)$,
      $#xs($#lxseal($Gamma$)$, $emptyset$, $#mregular$, $tau'_p$, $tau_p$)
        quad #pnoforbidden($Gamma$, $tau_p$) quad #pnoforbidden($Gamma$, $tau'_p$)$,
      $Y_c subset.eq Y
        quad U_c subset.eq U
        quad U_c subset.eq Y_c
        quad U_c inter ({alpha^?, beta^?} union #plftsnl($tau_p$) union #plftsnl($tau'_p$)) = emptyset$,
      $#ht($Gamma$, $#plftfilter($Gamma$, $alpha^?$, $Alpha$)$, $Y_c$, $U_c$, $v_c$, $tau'_c$)$,
      $#ht($Gamma$, $Alpha$, $Y$, $U$,
        $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v_c$)$,
        $#tmutb($beta^?$, $tau'_p$, $tau'_c$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [HasType-CyclicMutableBorrow],
      $Gamma tack.r alpha^? >= beta^? quad alpha^?, beta^? in.not #lforbidden($Gamma$)$,
      $#xs($#lxseal($Gamma$)$, $emptyset$, $#mregular$, $tau'_p$, $tau_p$)
        quad #pnoforbidden($Gamma$, $tau_p$) quad #pnoforbidden($Gamma$, $tau'_p$)$,
      $Y_2 subset.eq #phiddenof($v_c$)
        quad Y_2 subset.eq U
        quad Y_2 inter #cs($Gamma$) = emptyset$,
      $#ch($Gamma$, $Y_2$, $emptyset$, $#mregular$, $tau_c$, $tau'_c$)
        quad #pnoforbidden($Gamma$, $tau'_c$)$,
      $#phas_type($cal(D)$, $Delta$, $Gamma$, $emptyset$, $v_c$, $tau'_c$)$,
      $#ht($Gamma$, $Alpha$, $Y$, $U$,
        $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$,
        $#tmutb($beta^?$, $tau'_p$, $tau'_c$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [HasType-ReservedLoan],
      $Gamma tack.r alpha^? >= alpha'^? quad Gamma tack.r beta^? <= beta'^?
        quad alpha^?, alpha'^?, beta^?, beta'^? in.not #lforbidden($Gamma$)$,
      $#xs($#lxseal($Gamma$)$, $emptyset$, $#mregular$, $tau'_p$, $tau_p$)
        quad #xs($#lxseal($Gamma$)$, $Alpha$, $#mregular$, $#platest($tau_f$, $tau_s$)$, $tau'_f$)$,
      $#pnoforbidden($Gamma$, $tau_p$) quad #pnoforbidden($Gamma$, $tau'_p$)$,
      $#pnoforbidden($Gamma$, $#platest($tau_f$, $tau_s$)$) quad #pnoforbidden($Gamma$, $tau'_f$)$,
      $Y_c subset.eq Y
        quad U_c subset.eq U
        quad U_c subset.eq Y_c$,
      $U_c inter ({alpha^?, alpha'^?, beta^?, beta'^?} union #plftsnl($tau_p$) union #plftsnl($tau'_p$) \
          quad union #plftsnl($#platest($tau_f$, $tau_s$)$) union #plftsnl($tau'_f$)) = emptyset$,
      $#ht($Gamma$, $#plftfilter($Gamma$, $alpha^?$, $Alpha$)$, $Y_c$, $U_c$, $v_c$, $tau'_c$)$,
      $#ht($Gamma$, $Alpha$, $Y$, $U$,
        $#avrl($#lltrue$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
          $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$,
        $#tresl($alpha'^?$, $tau'_p$, $tau'_c$, $beta'^?$, $tau'_f$)$)$,
    ) $),
    $ #nrule(
      name: [HasType-SharedLoan-Hidden],
      $#ht($Gamma$, $Alpha$, $Y$, $U$, $v$, $tau$)$,
      $#ht($Gamma$, $Alpha$, $Y$, $U$, $#avsl($#llfalse$, $ell$, $alpha^?$, $v$)$, $tau$)$,
    ) $,
    $ #nrule(
      name: [HasType-Ghost],
      $#ht($Gamma$, $Alpha$, $Y$, $U$, $v$, $tau$)$,
      $#ht($Gamma$, $Alpha$, $Y$, $U$, $#avgh($v$, $#ov($eta$)$)$, $tau$)$,
    ) $,
    $ #nrule(
      name: [HasType-Box],
      $#ht($Gamma$, $Alpha$, $Y$, $U$, $v$, $tau$)$,
      $#ht($Gamma$, $Alpha$, $Y$, $U$, $#avbox($v$)$, $#tbox($tau$)$)$,
    ) $,
    [],
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [HasType-Bot],
      $Y_1 union.plus X subset.eq U quad Y_1 union.plus X subset.eq #phiddenof($v$)
        quad (Y_1 union.plus X) inter #cs($Gamma$) = emptyset
        quad #ch($Gamma$, $Y_1$, $Alpha$, $#mregular$, $#tobc($v$)$, $tau'$)$,
      $#xf($#lxwith($Gamma$, "exists", $#ex($Gamma$) union X$)$, $emptyset$, $Alpha$, $#kw("false")$, $tau'$)
        quad #jcompat($cal(D)$, $tau'$, $tau_b$)$,
      $#jforgetv($cal(D)$, $Delta$, $#lxext($#lxctx($Gamma$)$)$, $Alpha$, $#kw("false")$, $v$)
        quad cal(D) tack.r v ~ tau_b quad #pnoforbidden($Gamma$, $#tobc($v$)$)$,
      $#ht($Gamma$, $Alpha$, $Y$, $U$, $v$, $#tbot($tau_b$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [HasType-IfThenElse-True],
      $Y_v subset.eq Y quad U_v subset.eq U quad U_v subset.eq Y_v
        quad U_v inter #plftsnl($tau$) = emptyset
        quad #pnoforbidden($Gamma$, $tau$)$,
      $#ht($Gamma$, $Alpha$, $Y_v$, $U_v$, $v$, $tau'$)$,
      $#ht($Gamma$, $Alpha$, $Y$, $U$, $#avite($s$, $#lltrue$, $v$, $tau_(i,0)$, $tau$)$,
        $#tite($s$, $tau'$, $tau$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [HasType-IfThenElse-False],
      $Y_v subset.eq Y quad U_v subset.eq U quad U_v subset.eq Y_v
        quad U_v inter #plftsnl($tau$) = emptyset
        quad #pnoforbidden($Gamma$, $tau$)$,
      $#ht($Gamma$, $Alpha$, $Y_v$, $U_v$, $v$, $tau'$)$,
      $#ht($Gamma$, $Alpha$, $Y$, $U$, $#avite($s$, $#llfalse$, $v$, $tau_(i,0)$, $tau$)$,
        $#tite($s$, $tau$, $tau'$)$)$,
    ) $),
  ),
  caption: [Positional typing of #llbca values],
  ) <fig-llbca-has-type>
]

*Definition (an #llbca value has valid lifetimes):*\
We overload BC's validity notation $#jallvalid($Gamma$, $tau$)$ ("every lifetime
used in $tau$ is valid in $Gamma$", that is: is live in $Gamma$ or is $emptyset$)
to #llbca values: $#jallvalid($Gamma$, $v$)$
states that every optional lifetime stored in $v$ (except in the retained lists of DMB, ARL and GH
values) is empty or live in $Gamma$,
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
    $& #jallvalid($Gamma$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#ov($eta$)$)$) \
    & quad ::= #plftvalid($Gamma$, $alpha^?$)
      and #jallvalid($Gamma$, $tau_(p,0)$) and #jallvalid($Gamma$, $tau_p$) \
    & quad and #jallvalid($Gamma$, $tau_(c,0)$) and #jallvalid($Gamma$, $tau_c$)$,
    $& #jallvalid($Gamma$,
      $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $(#ov($tau_f^i$))$)$) \
    & quad ::= #plftvalid($Gamma$, $alpha^?$) and (forall gamma^? in Alpha_c, #plftvalid($Gamma$, $gamma^?$)) and #jallvalid($Gamma$, $tau_f$)
      and forall i. #jallvalid($Gamma$, $tau_f^i$)$,
    $& #jallvalid($Gamma$, $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$) \
    & quad ::= #plftvalid($Gamma$, $alpha^?$) and (forall gamma^? in Alpha_c, #plftvalid($Gamma$, $gamma^?$))
      and #jallvalid($Gamma$, $tau_(p,0)$) and #jallvalid($Gamma$, $tau_p$) \
    & quad and #jallvalid($Gamma$, $tau_(c,0)$) and #jallvalid($Gamma$, $tau_c$)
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
    $& #jallvalid($Gamma$, $#avdsb($alpha^?$, $tau_0$, $tau$)$) \
    & quad ::= #plftvalid($Gamma$, $alpha^?$) and #jallvalid($Gamma$, $tau_0$)
      and #jallvalid($Gamma$, $tau$)$,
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
      $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$, $#ov($eta$)$)$) \
    &quad ::= #plftvalid($Gamma$, $alpha^?$) and #plftvalid($Gamma$, $beta^?$)
      and #jallvalid($Gamma$, $v_l$) \
    &quad and #jallvalid($Gamma$, $tau_p$) and #jallvalid($Gamma$, $tau_c$)
      and #jallvalid($Gamma$, $tau_f$)$,
    $#jallvalid($Gamma$, $#avgh($v$, $#ov($eta$)$)$) ::= #jallvalid($Gamma$, $v$)$,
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
    $& #jallvalid($Gamma$, avadt($Tau$, $n$, $#kw("cons")$, $#pnone$, $#ov($tau$)$, $#ov($upsilon_k$)$, $#ov($eta_l$)$)) \
    & quad ::= (forall k. #jallvalid($Gamma$, $upsilon_k$)) and (forall l. #jlftlive($Gamma$, $eta_l$))$,
    $& #jallvalid($Gamma$, avadt($Tau$, $n$, $#kw("cons")$, $(#psome($#ov($alpha^?_i$)$))$, $#ov($tau_j$)$, $#ov($upsilon_k$)$, $#ov($eta_l$)$)) \
    & quad ::= (forall i. #plftvalid($Gamma$, $alpha^?_i$))
      and (forall j. #jallvalid($Gamma$, $tau_j$)) \
    & quad and (forall k. #jallvalid($Gamma$, $upsilon_k$)) and (forall l. #jlftlive($Gamma$, $eta_l$)).$,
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
    #jallvalid($Gamma$, $v$).
$

*Definition (forgettable #llbca value):*\
The structural judgement
$#fv($Gamma$, $mu^?$, $Alpha$, $Y$, $U$, $#kw("inside")$, $v$)$ is implied by BC (extended)
forgettability of a chain from the image (the converse does not hold); as in the typing, the multiset $Y$ is the budget funding the hidden lifetimes of
$v$ and $U subset.eq Y$ the binding budget its chains may bind, both split
between the parts of a value; unlike in the typing, a part does not see the binding budgets of
its siblings as consumed. As in BC, $mu^?$ is the lifetime of the innermost mutable borrow being
forgotten: forgetting an ADT value, we may assume that its hidden lifetimes outlive $mu^?$
(Forgettable-Adt), and so do the lifetimes $#ov($gamma_l$)$ that a constructor application binds from the
binding budget, as in ExtForgettable-Cons-Exists; folded fields ($not #kw("cons")$) are funded as roots and checked with nothing consumed. A cyclic mutable borrow
funds its content with the content's hidden lifetimes on top of its own budgets, as its typing does ($#pown($v$)$). It checks what dropping the value physically loses: a dead mutable borrow and
the borrow half of an activated reserved loan hold no content. We write
$#fvy($Gamma$, $mu^?$, $Alpha$, $Y$, $#kw("inside")$, $v$)$ for
$#fv($Gamma$, $mu^?$, $Alpha$, $Y$, $Y$, $#kw("inside")$, $v$)$, and $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $v$)$
for $#fvy($Gamma$, $emptyset$, $Alpha$, $#phiddenof($v$)$, $#kw("inside")$, $v$)$.
The leaves check BC forgettability of their image after a chain, both binding lifetimes paid from
the binding budget, as in HasType-Tail and HasType-Bot:
$
  & #cf($Gamma$, $mu^?$, $Alpha$, $U$, $#kw("inside")$, $tau$) ::= \
  & quad exists Y_1, X, tau'. thin Y_1 union.plus X subset.eq U
    and (Y_1 union.plus X) inter #cs($Gamma$) = emptyset
    and #ch($Gamma$, $Y_1$, $Alpha$, $#mregular$, $tau$, $tau'$) \
  & quad and #xf($#lxwith($Gamma$, "exists", $#ex($Gamma$) union X$)$, $mu^?$, $Alpha$, $#kw("inside")$, $tau'$).
$

*Definition (shared subtyping of an #llbca value as a BC type):*\
The judgement $#st($Gamma$, $m$, $v$, $tau$)$, where
$m in {#msharedstrict, #msharedexists($rho^?$)}$ is a shared mode of BC extended subtyping,
does not simply delegate the work to BC's shared subtyping.
Live mutable/shared borrows use their stored initial lifetime/type views.
Dead and cyclic mutable/shared borrows use their retained lifetime and their
pinned initial type views, and cyclic mutable loans relate their stored views through the pinned relation;
no rule looks up a matching loan.
The BC premises use extended subtyping in $#lxext($Gamma$)$, and the modes evolve as in
extended subtyping: the `-Exists` and `-View` rules and SharedSubtype-Lower are the additional rules of
$#msharedexists($rho^?$)$; SharedSubtype-Lower states that a view through a shared borrow also holds
through a shorter one, and SharedSubtype-ReservedLoan-Exists likewise checks the content of a reserved
loan through a view of some longer lifetime $mu^?$ while its loan premises use $rho^?$.

#[
  #show figure: set block(breakable: true)
  #figure(
    grid(
      columns: 2,
      column-gutter: 1.5em,
      row-gutter: 1.5em,
    $ #nrule(
      name: [SharedSubtype-Literal],
      $#xs($#lxext($Gamma$)$, $emptyset$, $m$, $l i t$, $tau_"lit"$)$,
      $#st($Gamma$, $m$,
        $#avliteral($#kw("transparent")$, $l i t$)$, $tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Var],
      $a in Delta$,
      $#st($Gamma$, $m$, $#avvar($a$, $v$)$, $a$)$,
    ) $,
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-MutableBorrow],
      $Gamma tack.r alpha_0 >= beta^?$,
      $#xs($#lxext($Gamma$)$, $emptyset$, $#pstrict($m$)$, $tau'_p$, $tau_(p,0)$)
        quad #st($Gamma$, $#pstrict($m$)$, $v_c$, $tau'_c$)$,
      $#st($Gamma$, $m$,
        $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v_c$)$,
        $#tmutb($beta^?$, $tau'_p$, $tau'_c$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-MutableBorrow-Exists],
      $m = #msharedexists($rho^?$) quad Gamma tack.r alpha_0 >= gamma^? quad Gamma tack.r alpha_0 >= beta^?$,
      $#jcompat($cal(D)$, $tau_(p,0)$, $tau''_p$)
        quad #st($Gamma$, $#pcross($Gamma$, $m$, $gamma^?$)$, $v_c$, $tau''_c$)$,
      $#xs($#lxext($Gamma$)$, $emptyset$, $m$, $#tmutb($gamma^?$, $tau''_p$, $tau''_c$)$,
        $#tmutb($beta^?$, $tau'_p$, $tau'_c$)$)$,
      $#st($Gamma$, $m$,
        $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v_c$)$,
        $#tmutb($beta^?$, $tau'_p$, $tau'_c$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-CyclicMutableBorrow],
      $Gamma tack.r alpha^? >= beta^?$,
      $#xs($#lxext($Gamma$)$, $emptyset$, $#pstrict($m$)$, $tau'_p$, $tau_(p,0)$)$,
      $#pn($Gamma$, $emptyset$, $#pstrict($m$)$, $tau_(c,0)$, $tau'_c$)$,
      $#st($Gamma$, $m$,
        $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$,
        $#tmutb($beta^?$, $tau'_p$, $tau'_c$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-CyclicMutableBorrow-Exists],
      $m = #msharedexists($rho^?$) quad Gamma tack.r alpha^? >= beta^?$,
      $#jcompat($cal(D)$, $tau_(p,0)$, $tau'_p$)$,
      $#pn($Gamma$, $emptyset$, $m$, $#tmutb($alpha^?$, $tau_(p,0)$, $tau_(c,0)$)$, $#tmutb($beta^?$, $tau'_p$, $tau'_c$)$)$,
      $#st($Gamma$, $m$,
        $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$,
        $#tmutb($beta^?$, $tau'_p$, $tau'_c$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-DeadMutableBorrow],
      $Gamma tack.r alpha^? >= beta^?$,
      $#xs($#lxext($Gamma$)$, $emptyset$, $#pstrict($m$)$, $tau'_p$, $tau_(p,0)$)$,
      $#pn($Gamma$, $emptyset$, $#pstrict($m$)$, $tau_(c,0)$, $tau'_c$)$,
      $#st($Gamma$, $m$,
        $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#ov($eta$)$)$,
        $#tmutb($beta^?$, $tau'_p$, $tau'_c$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-DeadMutableBorrow-Exists],
      $m = #msharedexists($rho^?$) quad Gamma tack.r alpha^? >= beta^?$,
      $#jcompat($cal(D)$, $tau_(p,0)$, $tau'_p$)$,
      $#pn($Gamma$, $emptyset$, $m$, $#tmutb($alpha^?$, $tau_(p,0)$, $tau_(c,0)$)$, $#tmutb($beta^?$, $tau'_p$, $tau'_c$)$)$,
      $#st($Gamma$, $m$,
        $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#ov($eta$)$)$,
        $#tmutb($beta^?$, $tau'_p$, $tau'_c$)$)$,
    ) $),
    $ #nrule(
      name: [SharedSubtype-SharedBorrow],
      $Gamma tack.r alpha_0 >= beta^?$,
      $#xs($#lxext($Gamma$)$, $emptyset$, $m$, $#tshrb($alpha_0$, $tau_0$)$, $#tshrb($beta^?$, $tau'$)$)$,
      $#st($Gamma$, $m$,
        $#avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$,
        $#tshrb($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-DeadSharedBorrow],
      $Gamma tack.r alpha^? >= beta^?$,
      $#xs($#lxext($Gamma$)$, $emptyset$, $m$, $#tshrb($alpha^?$, $tau_0$)$, $#tshrb($beta^?$, $tau'$)$)$,
      $#st($Gamma$, $m$,
        $#avdsb($alpha^?$, $tau_0$, $tau$)$,
        $#tshrb($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan],
      $Gamma tack.r alpha_0 <= beta^?$,
      $tau_"&" in tau_f :: tau_s$,
      $#xs($#lxext($Gamma$)$, $emptyset$, $m$, $#tmutl($beta^?$, $tau_"&"$)$, $tau'$)$,
      $#st($Gamma$, $m$,
        $#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$,
        $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan-Exists],
      $m = #msharedexists($rho^?$) quad Gamma tack.r rho^? <= beta^?$,
      $tau_"&" in tau_f :: tau_s$,
      $#xs($#lxext($Gamma$)$, $emptyset$, $m$, $#tmutl($beta^?$, $tau_"&"$)$, $tau'$)$,
      $#st($Gamma$, $m$,
        $#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$,
        $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-VirtualMutableLoan],
      $Gamma tack.r alpha_0 <= beta^?$,
      $tau_"&" in tau_f :: tau_s$,
      $#xs($#lxext($Gamma$)$, $emptyset$, $m$, $#tmutl($beta^?$, $tau_"&"$)$, $tau'$)$,
      $#st($Gamma$, $m$,
        $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$,
        $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-VirtualMutableLoan-Exists],
      $m = #msharedexists($rho^?$) quad Gamma tack.r rho^? <= beta^?$,
      $tau_"&" in tau_f :: tau_s$,
      $#xs($#lxext($Gamma$)$, $emptyset$, $m$, $#tmutl($beta^?$, $tau_"&"$)$, $tau'$)$,
      $#st($Gamma$, $m$,
        $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$,
        $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-CyclicMutableLoan],
      $tau_"&" in tau_f :: tau_s$,
      $#pn($Gamma$, $emptyset$, $m$, $#tmutl($beta^?$, $tau_"&"$)$, $tau'$)$,
      $#st($Gamma$, $m$,
        $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$,
        $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-FakeMutableLoan],
      $Gamma tack.r alpha^? <= beta^?
        quad #st($Gamma$, $#pstrict($m$)$, $v$, $tau'$)$,
      $#st($Gamma$, $m$,
        $#avfml($alpha^?$, $v$)$,
        $#tmutl($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-FakeMutableLoan-Exists],
      $m = #msharedexists($rho^?$) quad Gamma tack.r rho^? <= beta^?$,
      $#st($Gamma$, $#msharedstrict$, $v$, $tau'$)$,
      $#st($Gamma$, $m$,
        $#avfml($alpha^?$, $v$)$,
        $#tmutl($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-VirtualMutableLoan-Skip],
      $#st($Gamma$, $m$, $v$, $tau'$)$,
      $#st($Gamma$, $m$,
        $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$,
        $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-FakeMutableLoan-Skip],
      $#st($Gamma$, $m$, $v$, $tau'$)$,
      $#st($Gamma$, $m$,
        $#avfml($alpha^?$, $v$)$,
        $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan],
      $#st($Gamma$, $m$, $v$, $tau'$)$,
      $#st($Gamma$, $m$, $#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$)$,
        $#tshrl($beta^?$, $tau'$)$)$,
    ) $,
    [],
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-ReservedBorrow],
      $Gamma tack.r alpha_0 <= alpha'^? quad Gamma tack.r beta_0 >= beta'^?$,
      $tau_"&" in tau_p :: tau_s
        quad #xs($#lxext($Gamma$)$, $emptyset$, $#pstrict($m$)$, $tau'_f$, $tau_(f,0)$)$,
      $#xs($#lxext($Gamma$)$, $emptyset$, $m$,
        $#tresb($alpha'^?$, $tau_"&"$, $beta'^?$, $tau'_f$)$, $tau$)$,
      $#st($Gamma$, $m$,
        $#avrb($#kw("res")$, $ell$, $alpha_0$, $alpha$, $tau_p$, $tau_s$,
          $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$)$, $tau$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-ReservedBorrow-Exists],
      $m = #msharedexists($rho^?$) quad Gamma tack.r rho^? <= alpha'^? quad Gamma tack.r beta_0 >= beta'^?$,
      $tau_"&" in tau_p :: tau_s
        quad #jcompat($cal(D)$, $tau_(f,0)$, $tau'_f$)$,
      $#xs($#lxext($Gamma$)$, $emptyset$, $m$,
        $#tresb($alpha'^?$, $tau_"&"$, $beta'^?$, $tau'_f$)$, $tau$)$,
      $#st($Gamma$, $m$,
        $#avrb($#kw("res")$, $ell$, $alpha_0$, $alpha$, $tau_p$, $tau_s$,
          $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$)$, $tau$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-CyclicReservedBorrow],
      $Gamma tack.r beta_0 >= beta'^? quad tau_"&" in tau_p :: tau_s$,
      $#xs($#lxext($Gamma$)$, $emptyset$, $#pstrict($m$)$, $tau'_f$, $tau_(f,0)$)
        quad #xs($#lxext($Gamma$)$, $emptyset$, $#pstrict($m$)$, $tau_"&"$, $tau'_c$)$,
      $#st($Gamma$, $m$,
        $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$)$,
        $#tmutb($beta'^?$, $tau'_f$, $tau'_c$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-CyclicReservedBorrow-Exists],
      $m = #msharedexists($rho^?$) quad Gamma tack.r beta_0 >= beta'^? quad tau_"&" in tau_p :: tau_s$,
      $#jcompat($cal(D)$, $tau_(f,0)$, $tau'_f$)
        quad #pn($Gamma$, $emptyset$, $m$,
          $#tmutb($beta_0$, $tau_(f,0)$, $tau_"&"$)$, $#tmutb($beta'^?$, $tau'_f$, $tau'_c$)$)$,
      $#st($Gamma$, $m$,
        $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$)$,
        $#tmutb($beta'^?$, $tau'_f$, $tau'_c$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-ActivatedReservedBorrow],
      $#st($Gamma$, $m$, $v_b$,
        $#tmutb($beta'^?$, $tau'_f$, $tau'_p$)$)$,
      $#st($Gamma$, $m$,
        $#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)$,
        $#tresb($alpha'^?$, $tau'_p$, $beta'^?$, $tau'_f$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-ActivatedReservedBorrow-Skip],
      $#st($Gamma$, $m$, $v_b$, $tau$)$,
      $#st($Gamma$, $m$,
        $#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)$, $tau$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-ReservedBorrow-Right],
      $#st($Gamma$, $m$, $v$,
        $#tmutb($beta^?$, $tau_f$, $tau_p$)$)$,
      $#st($Gamma$, $m$, $v$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-ReservedLoan],
      $Gamma tack.r alpha_0 >= alpha'^? quad Gamma tack.r beta_0 <= beta'^?$,
      $#jcompat($cal(D)$, $tau_p$, $tau'_p$)$,
      $#st($Gamma$, $#pstrict($m$)$, $v_c$, $tau'_c$)$,
      $tau_"&" in tau_f :: tau_s$,
      $#xs($#lxext($Gamma$)$, $emptyset$, $m$,
        $#tresl($alpha'^?$, $tau'_p$, $tau'_c$, $beta'^?$, $tau_"&"$)$, $tau$)$,
      $#st($Gamma$, $m$,
        $#avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
          $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$, $tau$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-ReservedLoan-Exists],
      $m = #msharedexists($rho^?$) quad Gamma tack.r rho^? <= mu^?
        quad Gamma tack.r alpha_0 >= alpha'^? quad Gamma tack.r rho^? <= beta'^?$,
      $#jcompat($cal(D)$, $tau_p$, $tau'_p$)$,
      $#st($Gamma$, $#pcross($Gamma$, $#msharedexists($mu^?$)$, $alpha'^?$)$, $v_c$, $tau'_c$)$,
      $tau_"&" in tau_f :: tau_s$,
      $#xs($#lxext($Gamma$)$, $emptyset$, $m$,
        $#tresl($alpha'^?$, $tau'_p$, $tau'_c$, $beta'^?$, $tau_"&"$)$, $tau$)$,
      $#st($Gamma$, $m$,
        $#avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
          $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$, $tau$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-CyclicReservedLoan],
      $Gamma tack.r beta_0 <= beta'^? quad tau_"&" in tau_f :: tau_s$,
      $#xs($#lxext($Gamma$)$, $emptyset$, $m$,
        $#tmutl($beta'^?$, $tau_"&"$)$, $tau$)$,
      $#st($Gamma$, $m$,
        $#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$,
        $tau$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-CyclicReservedLoan-Exists],
      $m = #msharedexists($rho^?$) quad Gamma tack.r rho^? <= beta'^? quad tau_"&" in tau_f :: tau_s$,
      $#xs($#lxext($Gamma$)$, $emptyset$, $m$,
        $#tmutl($beta'^?$, $tau_"&"$)$, $tau$)$,
      $#st($Gamma$, $m$,
        $#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$,
        $tau$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-ActivatedReservedLoan],
      $Gamma tack.r #ldead($alpha'^?$)$,
      $#jcompat($cal(D)$, $tau_p$, $tau'_p$)$,
      $#xs($#lxext($Gamma$)$, $emptyset$, $#pstrict($m$)$, $tau_c$, $tau'_c$)$,
      $#st($Gamma$, $m$, $v_l$,
        $#tmutl($beta'^?$, $tau'_f$)$)$,
      $#st($Gamma$, $m$,
        $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$, $#ov($eta$)$)$,
        $#tresl($alpha'^?$, $tau'_p$, $tau'_c$, $beta'^?$, $tau'_f$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-ActivatedReservedLoan-Skip],
      $#st($Gamma$, $m$, $v_l$, $tau$)$,
      $#st($Gamma$, $m$,
        $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$, $#ov($eta$)$)$, $tau$)$,
    ) $),
    $ #nrule(
      name: [SharedSubtype-Ghost],
      $#st($Gamma$, $m$, $v$, $tau$)$,
      $#st($Gamma$, $m$, $#avgh($v$, $#ov($eta$)$)$, $tau$)$,
    ) $,
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-ReservedLoan-Dead-Right],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jcompat($cal(D)$, $tau_p$, $tau_c$)
        quad #jcompat($cal(D)$, $tau_c$, $tau_f$)$,
      $#st($Gamma$, $m$, $v$,
        $#tmutl($beta^?$, $tau_f$)$)$,
      $#st($Gamma$, $m$, $v$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$)$,
    ) $),
    $ #nrule(
      name: [SharedSubtype-Box],
      $#st($Gamma$, $m$, $v$, $tau'$)$,
      $#st($Gamma$, $m$, $#avbox($v$)$, $#tbox($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Tuple],
      $forall i. quad #st($Gamma$, $m$, $v_i$, $tau'_i$)$,
      $#st($Gamma$, $m$,
        $(#ov($v_i$))$, $(#ov($tau'_i$))$)$,
    ) $,
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-FnPtr],
      $tau' = #tfnptr($n$, $C'$, $#ov($tau'_k$)$, $tau'_"out"$)
        quad #xs($#lxext($Gamma$)$, $emptyset$, $m$, $tau_("fn",0)$, $tau'$)$,
      $#st($Gamma$, $m$,
        $#avfnptr($f$, $#ov($tau$)$, $tau_"fn"$, $tau_("fn",0)$)$, $tau'$)$,
    ) $),
    $ #nrule(
      name: [SharedSubtype-Bot-Bot],
      $#jcompat($cal(D)$, $tau$, $tau_b$)$,
      $#st($Gamma$, $m$, $#avbot($v^?$, $tau$)$,
        $#tbot($tau_b$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot-Enter],
      $#st($Gamma$, $m$, $v$, $tau'$)$,
      $#st($Gamma$, $m$, $#avbot($v$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot],
      $cal(D) tack.r v ~ tau_b$,
      $#st($Gamma$, $m$, $v$, $#tbot($tau_b$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Left],
      $#st($Gamma$, $m$, $v$, $tau'$)$,
      $#st($Gamma$, $m$, $#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan-Right],
      $#st($#lkill($Gamma$, $alpha^?$)$, $#msharedstrict$, $v$, $tau'$)$,
      $#st($Gamma$, $m$, $v$, $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Right],
      $#st($Gamma$, $m$, $v$, $tau'$)$,
      $#st($Gamma$, $m$, $v$, $#tshrl($alpha^?$, $tau'$)$)$,
    ) $,
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-MutableLoan-Right-Exists],
      $m = #msharedexists($rho^?$)$,
      $#st($Gamma$, $m$, $v$, $tau_1$)
        quad #xs($#lxext($Gamma$)$, $emptyset$, $m$, $tau_1$, $#tmutl($alpha^?$, $tau'$)$)$,
      $#st($Gamma$, $m$, $v$, $#tmutl($alpha^?$, $tau'$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-ReservedBorrow-Right-Exists],
      $m = #msharedexists($rho^?$)$,
      $#st($Gamma$, $m$, $v$, $tau_1$)
        quad #xs($#lxext($Gamma$)$, $emptyset$, $m$, $tau_1$,
          $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$)$,
      $#st($Gamma$, $m$, $v$, $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-Lower],
      $m = #msharedexists($rho'^?$) quad Gamma tack.r rho'^? <= rho^?$,
      $#st($Gamma$, $#msharedexists($rho^?$)$, $v$, $tau$)$,
      $#st($Gamma$, $m$, $v$, $tau$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-Adt],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#ov($alpha'^?_i$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length")$,
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $n < #dfield($T_d$, "constructors").#kw("length")
        quad #ov($eta_l$).#kw("length") = #dconsexists($T_d$, $n$).#kw("length")$,
      $m = #msharedexists($rho^?$) arrow.r.double forall l. thin Gamma tack.r eta_l >= rho^?$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha'^?_i,
        #dat($T_d$, "typeVars", $j$) |-> tau'_j,
        #dconsexistsat($T_d$, $n$, $l$) |-> eta_l}$,
      $#ov($upsilon_k$).#kw("length") =
        #dcons($T_d$, $n$).#kw("fields").#kw("length")$,
      $forall k. quad #st($Gamma$, $m$, $upsilon_k$,
        tsubst($sigma$, dconsfield($T_d$, $n$, $k$)))$,
      $#st($Gamma$, $m$,
        avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau_j$)$, $#ov($upsilon_k$)$, $#ov($eta_l$)$),
        $#tadt[$Tau$][$#ov($alpha'^?_i$)$][$#ov($tau'_j$)$]$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-Adt-View],
      $m = #msharedexists($rho^?$) quad #dlookup($cal(D)$, $Tau$) = T_d$,
      $#ov($alpha'^?_i$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length")$,
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $n < #dfield($T_d$, "constructors").#kw("length")$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha'^?_i,
        #dat($T_d$, "typeVars", $j$) |-> tau'_j,
        #dconsexistsat($T_d$, $n$, $l$) |-> rho^?}$,
      $#ov($upsilon_k$).#kw("length") =
        #dcons($T_d$, $n$).#kw("fields").#kw("length")$,
      $forall k. quad #st($Gamma$, $m$, $upsilon_k$,
        tsubst($sigma$, dconsfield($T_d$, $n$, $k$)))$,
      $#st($Gamma$, $m$,
        avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau_j$)$, $#ov($upsilon_k$)$, $#ov($eta$)$),
        $#tadt[$Tau$][$#ov($alpha'^?_i$)$][$#ov($tau'_j$)$]$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-Cons],
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $#ov($upsilon_k$).#kw("length") = #ov($mu_k$).#kw("length")$,
      $forall k. quad #st($Gamma$, $m$, $upsilon_k$, $mu_k$)$,
      $#st($Gamma$, $m$,
        avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau_j$)$, $#ov($upsilon_k$)$, $#ov($eta$)$),
        tcons($Tau$, $n$, $#ov($tau'_j$)$, $#ov($mu_k$)$))$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-Symbolic-Elim],
      $#st($Gamma$, $m$,
        $#avlit($#pnone$, $v_"lit"$)$, $tau_"lit"$)$,
      $#st($Gamma$, $m$,
        $#avlit($#psome($(s, #kw("vis"))$)$, $v_"lit"$)$, $tau_"lit"$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-SymbolicSubtype],
      $#st($Gamma$, $m$,
        $#avlit($#pnone$, $v_"lit"$)$, $tau_"lit"$)$,
      $#st($Gamma$, $m$,
        $#avlit($#psome($(s, #kw("vis"))$)$, $v_"lit"$)$,
        $#tsymb($s$, $tau_"lit"$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-IfThenElse-True],
      $#st($Gamma$, $m$, $v$, $tau'_0$)$,
      $#pn($Gamma$, $emptyset$, $m$, $tau_(i,0)$, $tau'_1$)$,
      $#st($Gamma$, $m$,
        $#avite($s$, $#lltrue$, $v$, $tau_(i,0)$, $tau$)$, $#tite($s$, $tau'_0$, $tau'_1$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-IfThenElse-False],
      $#pn($Gamma$, $emptyset$, $m$, $tau_(i,0)$, $tau'_0$)$,
      $#st($Gamma$, $m$, $v$, $tau'_1$)$,
      $#st($Gamma$, $m$,
        $#avite($s$, $#llfalse$, $v$, $tau_(i,0)$, $tau$)$, $#tite($s$, $tau'_0$, $tau'_1$)$)$,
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
In value subtyping and forgettability, $Gamma$ is an extended lifetime context
$#lxtriple($Gamma_0$, $X$, $emptyset$)$ built from an #llbca lifetime context $Gamma_0$, where $X$
contains the lifetimes that the BC premises on stored current types may bind
(Reorg-Subtype-Exists); elsewhere, an #llbca lifetime context $Gamma_0$ used in these judgements
stands for $#lxext($Gamma_0$)$. As in BC, the premises on stored promised and future types use
$#lxseal($Gamma$)$, and the other BC judgements ($#phas_type($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v$, $tau$)$,
lifetime comparisons) use the lifetime context of $Gamma$.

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
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Subtype-Literal-Value],
      $$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avliteral($#lltrue$, $l i t$)$, $#avliteral($#llfalse$, $l i t$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Subtype-MutableBorrow],
      $Gamma tack.r alpha^? >= beta^?$,
      $#xs($#lxseal($Gamma$)$, $emptyset$, $#mregular$, $tau'_p$, $tau_p$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $alpha_0$, $Alpha$)$,
          $Lambda union {ell}$, $v_c$, $v'_c$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v_c$)$,
        $#avmb($ell$, $alpha_0$, $beta^?$, $tau_(p,0)$, $tau'_p$, $v'_c$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Subtype-DeadMutableBorrow],
      $Gamma tack.r alpha^? >= beta^?$,
      $#xs($#lxseal($Gamma$)$, $emptyset$, $#mregular$, $tau'_p$, $tau_p$)$,
      $#ch($Gamma$, $#ov($eta$)$, $emptyset$, $#mregular$, $tau_c$, $tau'_c$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#ov($eta$)$)$,
        $#avdmb($beta^?$, $tau_(p,0)$, $tau'_p$, $tau_(c,0)$, $tau'_c$, $#ov($eta$)$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Subtype-CyclicMutableBorrow],
      $Gamma tack.r alpha^? >= beta^?
        quad #xs($#lxseal($Gamma$)$, $emptyset$, $#mregular$, $tau'_p$, $tau_p$)
        quad #ch($Gamma$, $#phiddenof($v_c$)$, $emptyset$, $#mregular$, $tau_c$, $tau'_c$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha_c$,
          $Lambda union {ell}$, $v_c$, $v'_c$)
        quad #phas_type($cal(D)$, $Delta$, $Gamma$, $emptyset$, $v'_c$, $tau'_c$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$,
        $#avcmb($ell$, $Alpha_c$, $beta^?$, $tau_(p,0)$, $tau'_p$, $tau_(c,0)$, $tau'_c$, $v'_c$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Subtype-SharedBorrow],
      $Gamma tack.r alpha^? >= beta^?
        quad #xs($#lxseal($Gamma$)$, $emptyset$, $#msharedexists($beta^?$)$, $tau$, $tau'$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$,
        $#avsb($ell$, $alpha_0$, $tau_0$, $beta^?$, $tau'$)$)$,
    ) $),
    $ #nrule(
      name: [Subtype-DeadSharedBorrow],
      $Gamma tack.r alpha^? >= beta^?
        quad #xs($#lxseal($Gamma$)$, $emptyset$, $#msharedexists($beta^?$)$, $tau$, $tau'$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avdsb($alpha^?$, $tau_0$, $tau$)$,
        $#avdsb($beta^?$, $tau_0$, $tau'$)$)$,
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
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Subtype-VirtualMutableLoan],
      $Gamma tack.r alpha <= beta$,
      $#pprefix($tau_s$, $tau'_s$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$, $v'$)$,
      $#psubtype_sequence($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau_f$, $tau'_s$)$,
      $#phas_type($cal(D)$, $Delta$, $#lkill($Gamma$, $alpha_0$)$, $Alpha$, $v'$, $tau_f$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("true")$, $v'$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$,
        $#avvml($alpha_0$, $beta$, $v'$, $tau_f$, $tau'_s$)$)$,
    ) $),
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
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Subtype-SharedLoan],
      $Gamma tack.r alpha^? <= beta^?
        quad #kw("vis")' = #lltrue arrow.r.double (beta^? = alpha^? or beta^? in.not #phiddenof($v'$))$,
      $#kw("vis")' = #llfalse arrow.r.double
        ((#kw("vis") = #llfalse and beta^? = alpha^?) or Gamma tack.r #ldead($beta^?$)
          or exists gamma^? in Alpha, Gamma tack.r beta^? <= gamma^? and gamma^? in.not #phiddenof($v'$))$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$,
        $(#kw("if") #kw("vis")' #kw("then") Alpha union {beta^?} #kw("else") Alpha)$,
        $Lambda union {ell}$, $v$, $v'$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$)$,
        $#avsl($#kw("vis")'$, $ell$, $beta^?$, $v'$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Subtype-ReservedBorrow],
      $Gamma tack.r alpha <= alpha' quad Gamma tack.r beta^? >= beta'^?$,
      $#pprefix($tau_s$, $tau'_s$)
        quad #psubtype_sequence($cal(D)$, $Delta$, $Gamma$,
          $#plftfilter($Gamma$, $beta_0$, $Alpha$)$, $tau_p$, $tau'_s$)$,
      $#xs($#lxseal($Gamma$)$, $emptyset$, $#mregular$, $tau'_f$, $tau_f$)$,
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
      $#xs($#lxseal($Gamma$)$, $emptyset$, $#mregular$, $tau'_f$, $tau_f$)$,
      $#psubtype_sequence($cal(D)$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $beta_0$, $Alpha$)$,
        $tau_p$, $tau'_s$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$)$,
        $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta'^?$, $tau_(f,0)$, $tau'_f$, $tau_p$, $tau'_s$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Subtype-ActivatedReservedBorrow],
      $#xs($Gamma$, $Alpha$, $#mregular$,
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
      $#xs($#lxseal($Gamma$)$, $emptyset$, $#mregular$, $tau'_p$, $tau_p$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $alpha_0$, $Alpha$)$,
        $Lambda union {ell}$, $v_c$, $v'_c$)$,
      $#pprefix($tau_s$, $tau'_s$)
        quad #psubtype_sequence($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau_f$, $tau'_s$)$,
      $not #kw("res")' arrow.r.double
        ((Gamma tack.r #ldead($alpha'^?$)) and
          #jforgetv($cal(D)$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $alpha_0$, $Alpha$)$, $#kw("true")$, $v'_c$))$,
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
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha_c$,
        $Lambda union {ell}$, $v_c$, $v'_c$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha_c$, $#kw("true")$, $v'_c$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$,
        $#avcrl($#kw("vis")'$, $ell$, $Alpha_c$, $beta_0$, $beta'$, $tau_f$, $tau'_s$, $v'_c$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Subtype-ActivatedReservedLoan],
      $#ch($Gamma$, $#ov($eta$)$, $Alpha$, $#mregular$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$,
        $#tresl($alpha'^?$, $tau'_p$, $tau'_c$, $beta'^?$, $tau'_f$)$)$,
      $Gamma tack.r #ldead($alpha'^?$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v_l$, $v'_l$)$,
      $#phas_type($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v'_l$,
        $#tmutl($beta'^?$, $tau'_f$)$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$, $#ov($eta$)$)$,
        $#avarl($alpha'^?$, $tau'_p$, $tau'_c$, $beta'^?$, $tau'_f$, $v'_l$, $#ov($eta$)$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Subtype-ActivatedReservedLoan-Left],
      $X subset.eq #ov($eta$)
        quad #xf($#lxwith($Gamma$, "exists", $#ex($Gamma$) union X$)$, $emptyset$, $emptyset$, $#kw("false")$,
        $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)
        quad Gamma tack.r #ldead($alpha^?$)$,
      $#psubtyped_val_sequence($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $v_l$, $[#tmutl($beta^?$, $tau_f$)]$, $v$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$, $#ov($eta$)$)$, $#avgh($v$, $#ov($eta$)$)$)$,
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
        $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v$, $#ov($eta$)$)$)$,
    ) $),
    $ #nrule(
      name: [Subtype-Ghost],
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$, $v'$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $#avgh($v$, $#ov($eta$)$)$, $#avgh($v'$, $#ov($eta$)$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Box],
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$, $v'$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avbox($v$)$, $#avbox($v'$)$)$,
    ) $,
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Subtype-FnPtr],
      $tau'_"fn" = #tfnptr($n'$, $C'$, $#ov($tau'$)$, $tau'$)
        quad #xs($Gamma$, $emptyset$, $#mregular$, $tau_"fn"$, $tau'_"fn"$)$,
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
      $#phas_type($cal(D)$, $Delta$, $#lkill($Gamma$, $alpha$)$, $Alpha$, $v'$, $tau_f$)$,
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
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Subtype-Tuple],
      $forall i. quad #jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$,
        $Lambda union loansOf({v_j | j != i})
          union loansOf({v'_j | j < i})$,
        $v_i$, $v'_i$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $(#ov($v_i$))$, $(#ov($v'_i$))$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Subtype-Adt],
      $(#kw("cons") arrow.l.r.double #ov($alpha^?$)^? = #pnone)
        quad (#kw("cons")' arrow.l.r.double #ov($alpha'^?_i$)^? = #pnone)$,
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $forall #ov($alpha^?$), #ov($alpha'^?_i$).
        thin #ov($alpha^?$)^? = #psome($#ov($alpha^?$)$) and
        #ov($alpha'^?_i$)^? = #psome($#ov($alpha'^?_i$)$)
        arrow.r.double #xs($Gamma$, $Alpha$, $#mregular$,
          $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau_j$)$]$,
          $#tadt[$Tau$][$#ov($alpha'^?_i$)$][$#ov($tau'_j$)$]$)$,
      $#ov($upsilon_k$).#kw("length") = #ov($upsilon'_k$).#kw("length")$,
      $forall k. quad #jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$,
        $Lambda union loansOf({upsilon_j | j != k})
          union loansOf({upsilon'_j | j < k})$,
        $upsilon_k$, $upsilon'_k$)$,
      $not #kw("cons")' arrow.r.double
       (exists T_d, #ov($alpha'^?_i$). thin #ov($alpha'^?_i$)^? = #psome($#ov($alpha'^?_i$)$)
       and #dlookup($cal(D)$, $Tau$) = T_d and \
       quad #ov($alpha'^?_i$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length")
       and n < #dfield($T_d$, "constructors").#kw("length") and \
       quad #ov($eta_l$).#kw("length") = #dconsexists($T_d$, $n$).#kw("length") and \
       quad #kw("let") thin sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha'^?_i,
         #dat($T_d$, "typeVars", $j$) |-> tau'_j,
         #dconsexistsat($T_d$, $n$, $l$) |-> eta_l} thin #kw("in") \
       quad forall k. quad
         #phas_type($cal(D)$, $Delta$, $Gamma$, $Alpha$, $upsilon'_k$,
           tsubst($sigma$, dconsfield($T_d$, $n$, $k$))))$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau_j$)$, $#ov($upsilon_k$)$, $#ov($eta_l$)$),
        avadt($Tau$, $n$, $#kw("cons")'$, $#ov($alpha'^?_i$)^?$, $#ov($tau'_j$)$,
          $#ov($upsilon'_k$)$, $#ov($eta_l$)$))$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Subtype-Symbolic-Elim],
      $$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avlit($#psome($(s, #lltrue)$)$, $v_"lit"$)$,
        $#avlit($#psome($(s, #llfalse)$)$, $v_"lit"$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Subtype-SymbolicSubtype],
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avlit($#pnone$, $v_"lit"$)$, $#avlit($#pnone$, $v'_"lit"$)$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avlit($#psome($(s, #kw("vis"))$)$, $v_"lit"$)$,
        $#avlit($#psome($(s, #kw("vis"))$)$, $v'_"lit"$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Subtype-IfThenElse],
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$, $v'$)
        quad #xs($Gamma$, $Alpha$, $#mregular$, $tau$, $tau'$)$,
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
      $#fv($Gamma$, $mu^?$, $Alpha$, $Y$, $U$, $#kw("inside")$,
        $#avvar($a$, $v$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Literal],
      $$,
      $#fv($Gamma$, $mu^?$, $Alpha$, $Y$, $U$, $#kw("inside")$,
        $#avlit($(s, #kw("vis"))^?$, $v_"lit"$)$)$,
    ) $,
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Forgettable-DeadMutableBorrow],
      $beta^? in.not #lforbidden($Gamma$)$,
      $#fv($Gamma$, $mu^?$, $Alpha$, $Y$, $U$, $#kw("inside")$,
        $#avdmb($beta^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#ov($eta$)$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Forgettable-MutableLoan],
      $#cf($Gamma$, $mu^?$, $Alpha$, $U$, $#kw("inside")$,
        $#tmutl($beta$, $#platest($tau_f$, $tau_s$)$)$)$,
      $#fv($Gamma$, $mu^?$, $Alpha$, $Y$, $U$, $#kw("inside")$,
        $#avml($#kw("vis")$, $ell$, $beta_0$, $beta$, $tau_f$, $tau_s$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Forgettable-CyclicMutableLoan],
      $#cf($Gamma$, $mu^?$, $Alpha$, $U$, $#kw("inside")$,
        $#tmutl($beta^?$, $#platest($tau_f$, $tau_s$)$)$)$,
      $#fv($Gamma$, $mu^?$, $Alpha$, $Y$, $U$, $#kw("inside")$,
        $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $beta^?$, $tau_f$, $tau_s$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Forgettable-CyclicMutableBorrow],
      $Y_1 subset.eq U quad Y_1 inter #cs($Gamma$) = emptyset
        quad #ch($Gamma$, $Y_1$, $emptyset$, $#mregular$, $tau_c$, $tau_p$)$,
      $#fv($Gamma$, $alpha^?$, $Alpha_c$, $#phiddenof($v_c$) union.plus Y$,
        $#phiddenof($v_c$) union.plus U$, $#kw("true")$, $v_c$)$,
      $#fv($Gamma$, $mu^?$, $Alpha$, $Y$, $U$, $#kw("inside")$,
        $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Forgettable-VirtualMutableLoan],
      $#cf($Gamma$, $mu^?$, $Alpha$, $U$, $#kw("inside")$,
        $#tmutl($beta$, $#platest($tau_f$, $tau_s$)$)$)$,
      $#fv($Gamma$, $mu^?$, $Alpha$, $Y$, $U$, $#kw("inside")$, $v$)$,
      $#fv($Gamma$, $mu^?$, $Alpha$, $Y$, $U$, $#kw("inside")$,
        $#avvml($beta_0$, $beta$, $v$, $tau_f$, $tau_s$)$)$,
    ) $),
    $ #nrule(
      name: [Forgettable-FakeMutableLoan],
      $#kw("inside") = #kw("true") or Gamma tack.r #ldead($beta^?$)$,
      $#fv($Gamma$, $mu^?$, $Alpha$, $Y$, $U$, $#kw("inside")$, $v$)$,
      $#fv($Gamma$, $mu^?$, $Alpha$, $Y$, $U$, $#kw("inside")$,
        $#avfml($beta^?$, $v$)$)$,
    ) $,
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Forgettable-SharedLoan],
      $#kw("vis") = #lltrue arrow.r.double
        (#kw("inside") = #kw("true") or Gamma tack.r #ldead($beta^?$)
          or (exists gamma^? in Alpha, Gamma tack.r beta^? <= gamma^?))$,
      $#fv($Gamma$, $mu^?$,
        $(#kw("if") thin #kw("vis") = #lltrue thin #kw("then") thin Alpha union {beta^?}
          thin #kw("else") thin Alpha)$, $Y$, $U$, $#kw("inside")$, $v$)$,
      $#fv($Gamma$, $mu^?$, $Alpha$, $Y$, $U$, $#kw("inside")$,
        $#avsl($#kw("vis")$, $ell$, $beta^?$, $v$)$)$,
    ) $),
    $ #nrule(
      name: [Forgettable-SharedBorrow],
      $$,
      $#fv($Gamma$, $mu^?$, $Alpha$, $Y$, $U$, $#kw("inside")$,
        $#avsb($ell$, $beta_0$, $tau_0$, $beta^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-DeadSharedBorrow],
      $$,
      $#fv($Gamma$, $mu^?$, $Alpha$, $Y$, $U$, $#kw("inside")$,
        $#avdsb($beta^?$, $tau_0$, $tau$)$)$,
    ) $,
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Forgettable-ReservedBorrow],
      $#kw("res") arrow.r.double #cf($Gamma$, $mu^?$, $Alpha$, $U$, $#kw("inside")$,
        $#tresb($alpha$, $#platest($tau_p$, $tau_s$)$, $beta^?$, $tau_f$)$)$,
      $not #kw("res") arrow.r.double #cf($Gamma$, $mu^?$, $Alpha$, $U$, $#kw("inside")$,
        $#tmutb($beta^?$, $tau_f$, $#platest($tau_p$, $tau_s$)$)$)$,
      $#fv($Gamma$, $mu^?$, $Alpha$, $Y$, $U$, $#kw("inside")$,
        $#avrb($#kw("res")$, $ell$, $alpha_0$, $alpha$, $tau_p$, $tau_s$,
          $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Forgettable-ActivatedReservedBorrow],
      $#cf($Gamma$, $mu^?$, $Alpha$, $U$, $#kw("inside")$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$)$,
      $#fv($Gamma$, $mu^?$, $Alpha$, $Y$, $U$, $#kw("inside")$, $v_b$)$,
      $#fv($Gamma$, $mu^?$, $Alpha$, $Y$, $U$, $#kw("inside")$,
        $#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Forgettable-CyclicReservedBorrow],
      $#cf($Gamma$, $mu^?$, $Alpha$, $U$, $#kw("inside")$,
        $#tmutb($beta^?$, $tau_f$, $#platest($tau_p$, $tau_s$)$)$)$,
      $#fv($Gamma$, $mu^?$, $Alpha$, $Y$, $U$, $#kw("inside")$,
        $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Forgettable-ReservedLoan],
      $Y_1 subset.eq U quad Y_1 inter #cs($Gamma$) = emptyset
        quad #ch($#lkill($Gamma$, $alpha^?$)$, $Y_1$, $emptyset$, $#mregular$, $#tobc($v_c$)$, $tau_p$)$,
      $#pnoforbidden($#lkill($Gamma$, $alpha^?$)$, $#tobc($v_c$)$)$,
      $#fv($Gamma$, $alpha^?$, $#plftfilter($Gamma$, $alpha_0$, $Alpha$)$, $Y$, $U$, $#kw("true")$, $v_c$)$,
      $#cf($Gamma$, $mu^?$,
        $Alpha$, $U$, $#kw("inside")$,
        $#tmutl($beta^?$, $#platest($tau_f$, $tau_s$)$)$)$,
      $#fv($Gamma$, $mu^?$, $Alpha$, $Y$, $U$, $#kw("inside")$,
        $#avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
          $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Forgettable-ActivatedReservedLoan],
      $alpha^? in.not #lforbidden($Gamma$)$,
      $#cf($Gamma$, $mu^?$, $Alpha$, $U$, $#kw("inside")$, $#tmutl($beta^?$, $tau_f$)$)$,
      $#fv($Gamma$, $mu^?$, $Alpha$, $Y$, $U$, $#kw("inside")$, $v_l$)$,
      $#fv($Gamma$, $mu^?$, $Alpha$, $Y$, $U$, $#kw("inside")$,
        $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$, $#ov($eta$)$)$)$,
    ) $),
    $ #nrule(
      name: [Forgettable-Ghost],
      $#fv($Gamma$, $mu^?$, $Alpha$, $Y$, $U$, $#kw("inside")$, $v$)$,
      $#fv($Gamma$, $mu^?$, $Alpha$, $Y$, $U$, $#kw("inside")$, $#avgh($v$, $#ov($eta$)$)$)$,
    ) $,
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Forgettable-CyclicReservedLoan],
      $#cf($Gamma$, $mu^?$, $Alpha$, $U$, $#kw("inside")$,
        $#tmutl($beta$, $#platest($tau_f$, $tau_s$)$)$)$,
      $#fv($Gamma$, $mu^?$, $Alpha$, $Y$, $U$, $#kw("inside")$,
        $#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$)$,
    ) $),
    $ #nrule(
      name: [Forgettable-Box],
      $#fv($Gamma$, $mu^?$, $Alpha$, $Y$, $U$, $#kw("true")$, $v$)$,
      $#fv($Gamma$, $mu^?$, $Alpha$, $Y$, $U$, $#kw("inside")$, $#avbox($v$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Bottom],
      $$,
      $#fv($Gamma$, $mu^?$, $Alpha$, $Y$, $U$, $#kw("inside")$,
        $#avbot($v^?$, $tau$)$)$,
    ) $,

    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Forgettable-Tuple],
      $union.plus.big_i Y_i subset.eq Y
        quad forall i. thin #phiddenof($v_i$) subset.eq Y_i
        quad union.plus.big_i U_i subset.eq U
        quad forall i. thin U_i subset.eq Y_i$,
      $forall i. quad #fv($Gamma$,
        $mu^?$, $Alpha$, $Y_i$, $U_i$, $#kw("inside")$, $v_i$)$,
      $#fv($Gamma$, $mu^?$, $Alpha$, $Y$, $U$, $#kw("inside")$,
        $(#ov($v_i$))$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Forgettable-FnPtr],
      $$,
      $#fv($Gamma$, $mu^?$, $Alpha$, $Y$, $U$, $#kw("inside")$,
        $#avfnptr($f$, $#ov($tau$)$, $tau_"fn"$, $tau_("fn",0)$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Forgettable-MutableBorrow],
      $Y_1 subset.eq U quad Y_1 inter #cs($Gamma$) = emptyset
        quad #ch($#lkill($Gamma$, $beta^?$)$, $Y_1$, $emptyset$, $#mregular$, $#tobc($v_c$)$, $tau_p$)$,
      $#pnoforbidden($#lkill($Gamma$, $beta^?$)$, $#tobc($v_c$)$)$,
      $#fv($Gamma$, $beta^?$, $#plftfilter($Gamma$, $beta_0$, $Alpha$)$, $Y$, $U$, $#kw("true")$, $v_c$)$,
      $#fv($Gamma$, $mu^?$, $Alpha$, $Y$, $U$, $#kw("inside")$,
        $#avmb($ell$, $beta_0$, $beta^?$, $tau_(p,0)$, $tau_p$, $v_c$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Forgettable-Adt],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $(#kw("cons") arrow.l.r.double #ov($alpha^?$)^? = #pnone)
        quad #dfield($T_d$, "typeVars").#kw("length") = #ov($tau$).#kw("length")$,
      $n < #dfield($T_d$, "constructors").#kw("length") quad
        #ov($upsilon_k$).#kw("length") =
          #dcons($T_d$, $n$).#kw("fields").#kw("length")$,
      $not #kw("cons") arrow.r.double
        exists #ov($alpha^?$). thin #ov($alpha^?$)^? = #psome($#ov($alpha^?$)$) and
        #dfield($T_d$, "lifetimes").#kw("length") = #ov($alpha^?$).#kw("length") and \
        #cf($Gamma$, $mu^?$, $Alpha$, $U$, $#kw("inside")$,
          $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]$)$,
      $(not #kw("cons") arrow.r.double #ov($gamma_l$) = [])
        quad (#ov($gamma_l$) != [] arrow.r.double
          #ov($gamma_l$).#kw("length") = #dconsexists($T_d$, $n$).#kw("length")
          and #pnodup($#ov($gamma_l$)$))
        quad {#ov($gamma_l$)} inter #cs($Gamma$) = emptyset$,
      $Gamma' = #lextendc($Gamma$, ${mu^? <= eta_l | l} union {mu^? <= gamma_l | l}$)$,
      $(#kw("cons") arrow.r.double union.plus.big_k Y_k subset.eq Y and
          #ov($gamma_l$) union.plus union.plus.big_k U_k subset.eq U and
          forall k. thin #phiddenof($upsilon_k$) subset.eq Y_k)
        quad (not #kw("cons") arrow.r.double forall k. thin Y_k = #phiddenof($upsilon_k$))$,
      $forall k. thin U_k subset.eq Y_k$,
      $C_k = (#kw("if") #kw("cons") #kw("then") #cs($Gamma'$) #kw("else") emptyset)$,
      $forall k. quad #fv($#lxwith($Gamma'$, "consumed", $C_k$)$,
        $mu^?$, $Alpha$, $Y_k$, $U_k$, $#kw("inside")$, $upsilon_k$)$,
      $#fv($Gamma$, $mu^?$, $Alpha$, $Y$, $U$, $#kw("inside")$,
        avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon_k$)$, $#ov($eta_l$)$))$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Forgettable-IfThenElse],
      $#fv($Gamma$, $mu^?$, $Alpha$, $Y$, $U$, $#kw("inside")$, $v$)$,
      $#cf($Gamma$, $mu^?$, $Alpha$, $U$, $#kw("inside")$, $tau$)$,
      $#fv($Gamma$, $mu^?$, $Alpha$, $Y$, $U$, $#kw("inside")$,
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
  [$#poverwritable($Omega$, $(#ov($v_i$))$)$], [$::=$],
    [$forall i, #poverwritable($Omega$, $v_i$)$],
  [$#poverwritable($Omega$, $#avbox($v$)$)$], [$::=$],
    [$#kw("true")$],
  [$#poverwritable($Omega$,
    $#avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$,
      $#ov($tau$)$, $#ov($upsilon_i$)$, $#ov($eta$)$)$)$], [$::=$],
    [$forall i, #poverwritable($Omega$, $upsilon_i$)$],
  [$#poverwritable($Omega$, $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v$)$)$],
    [$::=$], [$#kw("true")$],
  [$#poverwritable($Omega$, $#avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$)$],
    [$::=$], [$#kw("true")$],
  [$#poverwritable($Omega$, $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v$)$)$],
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
        $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$, $#ov($eta$)$)$)
          ::= #poverwritable($Omega$, $v_l$)$),
  grid.cell(colspan: 3,
    $#poverwritable($Omega$, $#avgh($v$, $#ov($eta$)$)$) ::= #poverwritable($Omega$, $v$)$),
  grid.cell(colspan: 3,
    $#poverwritable($Omega$,
        $#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$)
          ::= #kw("false")$),
  [$#poverwritable($Omega$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#ov($eta$)$)$)$],
    [$::=$], [$#kw("true")$],
  [$#poverwritable($Omega$, $#avdsb($alpha^?$, $tau_0$, $tau$)$)$],
    [$::=$], [$#kw("true")$],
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
shared borrow with any optional current lifetime; as in `SharedSubtype-SharedBorrow`,
its subtyping premise relates the whole borrow, in some shared mode $m$. `Copy-FnPtr` may change the
visible type of the copied function pointer to any function pointer type above
its pinned initial visible type by extended subtyping in `shared-strict` mode, as in its
well-formedness (the copy keeps the pinned type):
BC may copy a function pointer through a shared borrow, in which case the copy has
the type given by the shared view, which is anchored on the pinned type.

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
    grid.cell(x: 0, colspan: 2,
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
      $#pisshared($m$)
        quad #xs($#lxext($Gamma$)$, $emptyset$, $m$, $#tshrb($alpha_0$, $tau_0$)$, $#tshrb($beta$, $tau'$)$)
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
        $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$, $#ov($eta$)$)$, $v$)$,
    ) $),
    $ #nrule(
      name: [Copy-Ghost],
      $#jacopy($cal(D)$, $Delta$, $Gamma$, $v$, $v'$)$,
      $#jacopy($cal(D)$, $Delta$, $Gamma$, $#avgh($v$, $#ov($eta$)$)$, $#avgh($v'$, $#ov($eta$)$)$)$,
    ) $,
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Copy-Bottom-Skip],
      $#jacopy($cal(D)$, $Delta$, $Gamma$, $v$, $v'$)$,
      $#jacopy($cal(D)$, $Delta$, $Gamma$, $#avbot($v$, $tau$)$, $v'$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Copy-FnPtr],
      $tau'_"fn" = #tfnptr($n$, $C'$, $#ov($tau'$)$, $tau'$)
        quad #xs($#lxext($Gamma$)$, $emptyset$, $#msharedstrict$, $tau_("fn",0)$, $tau'_"fn"$)
        quad #jallvalid($Gamma$, $tau'_"fn"$)$,
      $#jacopy($cal(D)$, $Delta$, $Gamma$, $#avfnptr($f$, $#ov($tau$)$, $tau_"fn"$, $tau_("fn",0)$)$, $#avfnptr($f$, $#ov($tau$)$, $tau'_"fn"$, $tau_("fn",0)$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Copy-Symbolic-Elim],
      $#jacopy($cal(D)$, $Delta$, $Gamma$,
        $#avlit($#pnone$, $v_"lit"$)$, $#avlit($#pnone$, $v'_"lit"$)$)$,
      $#jacopy($cal(D)$, $Delta$, $Gamma$,
        $#avlit($#psome($(s, #kw("vis"))$)$, $v_"lit"$)$,
        $#avlit($#pnone$, $v'_"lit"$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Copy-IfThenElse-Skip],
      $#jacopy($cal(D)$, $Delta$, $Gamma$, $v$, $v'$)$,
      $#jacopy($cal(D)$, $Delta$, $Gamma$, $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$, $v'$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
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

Moveability traverses tuple and ADT fields, opaque type-variable and fake-loan
payloads, and the payloads retained by bottoms.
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
          $#ov($tau$)$, $#ov($upsilon_k$)$, $#ov($eta$)$))$,
    ) $,
    $ #nrule(
      name: [Moveable-MutableBorrow],
      $$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$,
        $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v_c$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-DeadMutableBorrow],
      $$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$,
        $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#ov($eta$)$)$)$,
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
      $$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$,
        $#avdsb($alpha^?$, $tau_0$, $tau$)$)$,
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
        $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$, $#ov($eta$)$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-Ghost],
      $#pamoveable($cal(D)$, $Delta$, $Omega$, $v$)$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$, $#avgh($v$, $#ov($eta$)$)$)$,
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

Operands and switches look through the ghost holders around literals and function pointers:
$
  #punghost($#avgh($v$, $#ov($eta$)$)$) &::= #punghost($v$) quad
    "if" #punghost($v$) "is a literal or a function-pointer value" \
  #punghost($v$) &::= v quad "otherwise"
$

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Op-Move],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $v$, $pi$)
        quad #pamoveable($cal(D)$, $Delta$, $Omega$, $v$)$,
      $#jcompat($cal(D)$, $#tobc($v$)$, $tau_"bot"$)$,
      $#jwrite($Omega$, $pi$,
        $#avbot($#pnone$, $tau_"bot"$)$, $Omega'$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $#emove($p$)$, $#punghost($v$)$, $Omega'$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Op-Copy],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $v$, $pi$)
        quad #jacopy($cal(D)$, $Delta$, $Gamma$, $#punghost($v$)$, $v'$)$,
      $#pshcclosed($Gamma$, $(\_ |-> v', Omega)$)$,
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
    grid.cell(x: 0, colspan: 2,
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
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Op-Cons],
      $Omega = Omega_0 quad #dlookup($cal(D)$, $Tau$) = T_d
        quad n < #dfield($T_d$, "constructors").#kw("length")$,
      $#dfield($T_d$, "lifetimes").#kw("length") = #ov($alpha_i$).#kw("length")
        quad #dfield($T_d$, "typeVars").#kw("length") = #ov($tau_j$).#kw("length")$,
      $forall i. quad #jlftlive($Gamma$, $alpha_i$)$,
      $forall j. #pwellformed($cal(D)$, $#tobc($Delta$)$, $tau_j$)$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha_i,
        #dat($T_d$, "typeVars", $j$) |-> tau_j,
        #dconsexistsat($T_d$, $n$, $l$) |-> emptyset}$,
      $forall k. quad cal(D) tack.r upsilon_k ~
        #tsubst($sigma$, dconsfield($T_d$, $n$, $k$))$,
      $forall k. quad #jeval($cal(D)$, $Delta$, $Gamma$,
        $(\_ |-> upsilon_(k-1), ..., \_ |-> upsilon_1, Omega_(k-1))$,
        $o p_k$, $upsilon_k$,
        $(\_ |-> upsilon_(k-1), ..., \_ |-> upsilon_1, Omega_k)$)$,
      $Omega_m = Omega'$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$,
        $#dcons($Tau$, $n$) chevron.l #ov($alpha_i$), #ov($tau_j$) chevron.r (o p_1, ..., o p_m)$,
        avadt($Tau$, $n$, $#kw("true")$, $#pnone$, $#ov($tau_j$)$,
          $(upsilon_1, ..., upsilon_m)$, $[]$), $Omega'$)$,
    ) $),
  ),
  caption: [#llbca operand evaluation rules],
) <fig-operand-eval>

#info[For the tuple and constructor evaluation, we need to temporarily push the intermediate values into anonymous variables as evaluating the operand afterwards may need to access some of their shared loans. Note however that this should leave the values unchanged: evaluating operands does not create loans.]

= Rvalues <sec-llbca-rvalues>

Below, by $ell$ fresh we mean that $ell$ does not occur in $Omega$. Borrow
creation always uses concrete, non-empty lifetimes; optional empty lifetimes
are introduced only by subtyping or when ending lifetimes during a reorganization
phase.

Operands are also rvalues. Because the reference uses one and the same
judgement for both, there is no rule to state here.
Rvalue evaluation may also give back #oabort.

Rvalue evaluation also returns a lifetime context:
$#jevalg($cal(D)$, $Delta$, $Gamma$, $Omega$, $r v$, $v$, $Gamma'$, $Omega'$)$. Only the
Rv-SharedBorrow rules extend $Gamma$. They record hidden constraints making the recorded set closed:
for each hidden lifetime $eta$ of a folded ADT value seen in mode $#msharedexists($rho$)$ in the
resulting context, from the new shared borrow or from a shared borrow of the environment, they
record $rho <= eta$ (needed by SharedSubtype-Adt; a view obtained by SharedSubtype-Lower from
$#msharedexists($rho$)$, or a reserved-loan content that SharedSubtype-ReservedLoan-Exists checks at a
content lifetime $mu = rho$, which may exceed its view lifetime, relies on the constraints recorded for $rho$). The mode propagates as in BC extended subtyping, crossing mutable
borrows and reserved loans with their initial lifetime $alpha_0$:
$
  & #pshc($Gamma$, $#msharedstrict$, $v$) ::= emptyset \
  & #pshc($Gamma$, $#msharedexists($rho$)$,
    $#avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon_k$)$, $#ov($eta_l$)$)$) ::= \
  & quad {rho <= eta_l | l} union union.big_k #pshc($Gamma$, $#msharedexists($rho$)$, $upsilon_k$) \
  & #pshc($Gamma$, $m$, $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v_c$)$) ::= \
  & quad #pshc($Gamma$, $#pcross($Gamma$, $m$, $alpha_0$)$, $v_c$) \
  & #pshc($Gamma$, $m$, $#avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
      $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$) ::= \
  & quad #pshc($Gamma$, $#pcross($Gamma$, $m$, $alpha_0$)$, $v_c$) \
  & #pshc($Gamma$, $m$, $(#ov($v_i$))$) ::= union.big_i #pshc($Gamma$, $m$, $v_i$) \
  & #pshc($Gamma$, $m$, $w$) ::= #pshc($Gamma$, $m$, $v$) quad "if" w "is one of:" \
  & quad #avbox($v$), #avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$), #avfml($alpha^?$, $v$),
    #avsl($#kw("vis")$, $ell$, $alpha^?$, $v$), #avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v$), \
  & quad #avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v$, $#ov($eta$)$),
    #avgh($v$, $#ov($eta$)$), #avbot($v$, $tau$), #avite($s$, $b$, $v$, $tau_(i,0)$, $tau$) \
  & #pshc($Gamma$, $m$, $v$) ::= emptyset quad "otherwise"
$
The closure $#lshcclose($Gamma$, $Omega$, $beta$, $v$)$ of $Gamma$ for a new shared borrow of
initial lifetime $beta$ whose loan holds $v$ is the first $Gamma_n$ such that $Gamma_(n+1) = Gamma_n$, where
$Gamma_0 = Gamma$ and
$
  Gamma_(i+1) = #lextendc($Gamma_i$, ${(lambda <= eta) in #pshc($Gamma_i$, $#msharedexists($beta$)$, $v$)
    union union.big_k #pshc($Gamma_i$, $#msharedexists($alpha_k$)$, $v_k$) | Gamma_i tack.r.not lambda <= eta}$)
$
with $(alpha_k, v_k)_k$ the initial lifetimes $alpha_k in.not #lhidden($Gamma$)$ of the shared borrows of
$Omega$ and the contents of their loans, as in $#pshcclosed($Gamma$, $Omega$)$. It exists: each step
before the last makes a new constraint $lambda <= eta$ entailed, with $lambda$ either $beta$ or an initial
lifetime of a borrow or loan of $Omega$ or $v$, and $eta in #phiddenadt($Omega$) union #phiddenadt($v$)$, a finite set. Its result
satisfies $#pshcclosed($Gamma_n$, $Omega$)$ and entails every constraint of
$#pshc($Gamma_n$, $#msharedexists($beta$)$, $v$)$.
We write $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $r v$, $v$, $Omega'$)$ for
$#jevalg($cal(D)$, $Delta$, $Gamma$, $Omega$, $r v$, $v$, $Gamma$, $Omega'$)$.

#[
  #show figure: set block(breakable: true)
  #figure(
  grid(
    columns: 2,
    column-gutter: 0em,
    row-gutter: 2em,
    grid.cell(x: 0, colspan: 2,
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
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Rv-SharedBorrow-Fresh],
      $#jplaceg($Gamma$, $Omega$, $p$, $#knoshrderef$, $v$, $pi$)$,
      $Gamma tack.r beta quad Gamma tack.r alpha >= beta$,
      $Gamma' = #lshcclose($Gamma$, $Omega'$, $beta$, $v$) quad #phcvalid($Gamma'$, $Omega'$)$,
      $#st($Gamma'$, $#msharedexists($beta$)$, $v$, $tau_c$)
        quad #jallvalid($Gamma$, $tau_c$)$,
      $ell in.not Omega$,
      $#jwrite($Omega$, $pi$, $#avsl($#lltrue$, $ell$, $alpha$, $v$)$, $Omega'$)$,
      $#jevalg($cal(D)$, $Delta$, $Gamma$, $Omega$, $#ebrw($p$)$,
        $#avsb($ell$, $beta$, $tau_c$, $beta$, $tau_c$)$,
        $Gamma'$, $Omega'$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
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
      $Gamma' = #lshcclose($Gamma$, $Omega'$, $beta$, $v$) quad #phcvalid($Gamma'$, $Omega'$)$,
      $#st($Gamma'$, $#msharedexists($beta$)$, $v$, $tau_c$)
        quad #jallvalid($Gamma$, $tau_c$)$,
      $ell' in.not Omega_1
        quad #jwrite($Omega_1$, $pi'$, $#avsl($#llfalse$, $ell'$, $beta$, $v$)$, $Omega'$)$,
      $#jevalg($cal(D)$, $Delta$, $Gamma$, $Omega$, $#ebrw($(p pconcat (* :: P))$)$,
        $#avsb($ell'$, $beta$, $tau_c$, $beta$, $tau_c$)$,
        $Gamma'$, $Omega'$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Rv-SharedBorrow-Loan],
      $#jenlargecyc($Gamma$, $Omega$, $Omega_1$)$,
      $#jplaceg($Gamma$, $Omega_1$, $p$, $#knoshrderef$,
        $#avsl($#lltrue$, $ell$, $alpha$, $v_l$)$, $pi$)$,
      $Gamma tack.r beta quad Gamma tack.r alpha >= beta$,
      $#jplaceval($Gamma$, $Omega_1$, $pi pconcat [ploan]$, $v_l$, $P$,
        $#kderef($beta$)$, $v$, $pi'$)$,
      $Gamma' = #lshcclose($Gamma$, $Omega'$, $beta$, $v$) quad #phcvalid($Gamma'$, $Omega'$)$,
      $#st($Gamma'$, $#msharedexists($beta$)$, $v$, $tau_c$)
        quad #jallvalid($Gamma$, $tau_c$)$,
      $ell' in.not Omega_1
        quad #jwrite($Omega_1$, $pi'$, $#avsl($#llfalse$, $ell'$, $beta$, $v$)$, $Omega'$)$,
      $#jevalg($cal(D)$, $Delta$, $Gamma$, $Omega$, $#ebrw($(p pconcat P)$)$,
        $#avsb($ell'$, $beta$, $tau_c$, $beta$, $tau_c$)$,
        $Gamma'$, $Omega'$)$,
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
        = #tfnptr($n$, $C$, $#ov($tau'_k$)$, $tau'$)$,
      $forall i, thin #jlftlive($#laddlivev($Gamma$, $#ov($beta$)$)$, $#topen($#ov($beta$)$, $kappa_i$)$)
        quad Gamma' = #lextend($Gamma$, $#ov($beta$)$, $#topen($#ov($beta$)$, $C$)$)$,
      $forall j, thin #jalllive($Gamma$, $tau_j$)
        quad forall j, thin #pwellformed($cal(D)$, $#tobc($Delta$)$, $tau_j$)$,
      $forall j, thin #dat($f_d$, "move", $j$) arrow.r.double
        #pmoveable($cal(D)$, $Delta$, $tau_j$)
        quad forall j, thin #dat($f_d$, "forget", $j$) arrow.r.double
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
  & quad ::= #avliteral($#llfalse$, $(#vcmp($dot.o_"cmp"$, $l i t_0$, $l i t_1$))$),
$
where #raw("arith"), #raw("arith_abort") and #raw("cmp") on literals are defined as in PL.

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
    &::= #pnolft($Gamma$, $tau_0$) and #pnolft($Gamma$, $tau_1$)
$
$
  & #pnolft($Gamma$, $#tfnptr($n$, $C$, $#ov($tau_k$)$, $tau$)$) ::= exists #ov($beta$). \
  & quad #pfreshv($n$, $#ov($beta$)$,
        $#plfts($Gamma$) union #plfts($#tfnptr($n$, $C$, $#ov($tau_k$)$, $tau$)$)$) \
  & quad and #jallvalid($#laddlivev($Gamma$, $#ov($beta$)$)$, $#topen($#ov($beta$)$, $C$)$) \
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
      $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#ov($eta$)$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) \
  #pnolft($Gamma$, $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) \
  #pnolft($Gamma$, $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$)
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
  #pnolft($Gamma$, $#avdsb($alpha^?$, $tau_0$, $tau$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) \
  #pnolft($Gamma$, $#avbox($v$)$) &::= #pnolft($Gamma$, $v$) \
  #pnolft($Gamma$, avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon_k$)$, $#ov($eta$)$))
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
      $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$, $#ov($eta$)$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) \
    &quad and #plftvalid($Gamma$, $beta^?$) \
    &quad and #pnolft($Gamma$, $v_l$) \
  #pnolft($Gamma$, $#avgh($v$, $#ov($eta$)$)$) &::= #pnolft($Gamma$, $v$) \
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
    #pnolft($Gamma$, $v$).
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
      name: [EndValue-DeadSharedBorrow],
      $#jend($cal(D)$, $Gamma$, $tau_0$, $tau'_0$)
        quad #jend($cal(D)$, $Gamma$, $tau$, $tau'$)$,
      $#jend($cal(D)$, $Gamma$,
        $#avdsb($alpha^?$, $tau_0$, $tau$)$,
        $#avdsb($alpha^?$, $tau'_0$, $tau'$)$)$,
    ) $,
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
        $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$, $#ov($eta$)$)$,
        $#avarl($alpha^?$, $tau'_p$, $tau'_c$, $beta^?$, $tau'_f$, $v'_l$, $#ov($eta$)$)$)$,
    ) $),
    $ #nrule(
      name: [EndValue-Ghost],
      $#jend($cal(D)$, $Gamma$, $v$, $v'$)$,
      $#jend($cal(D)$, $Gamma$, $#avgh($v$, $#ov($eta$)$)$, $#avgh($v'$, $#ov($eta$)$)$)$,
    ) $,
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
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [EndValue-MutBorrow],
      $#jend($cal(D)$, $Gamma$, $tau_(p,0)$, $tau'_(p,0)$)
        quad #jend($cal(D)$, $Gamma$, $tau_p$, $tau'_p$)$,
      $#jend($cal(D)$, $Gamma$, $v$, $v'$)$,
      $#jend($cal(D)$, $Gamma$,
        $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v$)$,
        $#avmb($ell$, $alpha_0$, $alpha^?$, $tau'_(p,0)$, $tau'_p$, $v'$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [EndValue-DeadMutBorrow],
      $#jend($cal(D)$, $Gamma$, $tau_(p,0)$, $tau'_(p,0)$)
        quad #jend($cal(D)$, $Gamma$, $tau_p$, $tau'_p$)$,
      $#jend($cal(D)$, $Gamma$, $tau_(c,0)$, $tau'_(c,0)$)
        quad #jend($cal(D)$, $Gamma$, $tau_c$, $tau'_c$)$,
      $#jend($cal(D)$, $Gamma$,
        $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#ov($eta$)$)$,
        $#avdmb($alpha^?$, $tau'_(p,0)$, $tau'_p$, $tau'_(c,0)$, $tau'_c$, $#ov($eta$)$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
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
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [EndValue-VirtualMutLoan],
      $#jend($cal(D)$, $Gamma$, $v$, $v'$)$,
      $#jend($cal(D)$, $Gamma$, $tau_f$, $tau'_f$)$,
      $forall i. #jend($cal(D)$, $Gamma$, $tau_f^i$, $tau'^i_f$)$,
      $#jend($cal(D)$, $Gamma$,
        $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $(#ov($tau_f^i$))$)$,
        $#avvml($alpha_0$, $alpha$, $v'$, $tau'_f$, $(#ov($tau'^i_f$))$)$)$,
    ) $),


    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [EndValue-Adt],
      $forall i. quad alpha'^?_i = #pendc($Gamma$, $alpha^?_i$)$,
      $forall j. quad #jend($cal(D)$, $Gamma$, $tau_j$, $rho_j$)$,
      $forall k. quad #jend($cal(D)$, $Gamma$, $upsilon_k$, $upsilon'_k$)$,
      $#jend($cal(D)$, $Gamma$, avadt($Tau$, $n$, $#llfalse$, $(#psome($#ov($alpha^?_i$)$))$, $#ov($tau_j$)$, $#ov($upsilon_k$)$, $#ov($eta$)$),
        avadt($Tau$, $n$, $#llfalse$, $(#psome($#ov($alpha'^?_i$)$))$, $#ov($rho_j$)$,
          $#ov($upsilon'_k$)$, $#ov($eta$)$))$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [EndValue-Cons],
      $#ov($tau_j$).#kw("length") = #ov($rho_j$).#kw("length")$,
      $forall j. quad #jcompat($cal(D)$, $tau_j$, $rho_j$)$,
      $forall k. quad #jend($cal(D)$, $Gamma$, $upsilon_k$, $upsilon'_k$)$,
      $#jend($cal(D)$, $Gamma$,
        avadt($Tau$, $n$, $#lltrue$, $#pnone$, $#ov($tau_j$)$, $#ov($upsilon_k$)$, $#ov($eta$)$),
        avadt($Tau$, $n$, $#lltrue$, $#pnone$, $#ov($rho_j$)$, $#ov($upsilon'_k$)$, $#ov($eta$)$))$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [EndValue-FnPtr],
      $forall j. quad tau'_j = #tsubst(${beta |-> emptyset | Gamma tack.r #ldead($beta$)}$, $tau_j$)$,
      $#jend($cal(D)$, $Gamma$, $tau_"fn"$, $tau'_"fn"$)
        quad #jend($cal(D)$, $Gamma$, $tau_("fn",0)$, $tau'_("fn",0)$)$,
      $#jend($cal(D)$, $Gamma$, $#avfnptr($f$, $#ov($tau_j$)$, $tau_"fn"$, $tau_("fn",0)$)$,
        $#avfnptr($f$, $#ov($tau'_j$)$, $tau'_"fn"$, $tau'_("fn",0)$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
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
layout arguments and ends only its actual fields. Because
$#pnolft($Gamma$, $v$)$ holds before the lifetime-ending judgement is applied,
the judgement does not remove any remaining value-level loan or borrow
constructor. We lift it pointwise to environments using the same notation;
every value premise retains the supplied target $Gamma$.

*Definition ($#box[#raw("endable_source")]$):* a BC type, located where the
enclosing shared loans are $Alpha$, is an *endable source* if it has an endable or
forgettable supertype (forgettable at $#kw("inside") = #kw("true")$, as in the premise of
`Subtype-MutableLoan-Right`):
$
  #pendablesource($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau$) ::= &
    exists tau'. thin #jsubtype($cal(D)$, $#tobc($Delta$)$, $Gamma$, $Alpha$, $tau$, $tau'$)
    and (#pendable($cal(D)$, $#tobc($Delta$)$, $Gamma$, $tau'$) \
  & quad or #jforgetbc($cal(D)$, $#tobc($Delta$)$, $Gamma$, $Alpha$, $#kw("true")$, $tau'$))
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
      #phas_type($cal(D)$, $Delta$, $Gamma$, $emptyset$, $v_c$, $tau_p$)) \
  & quad quad and #pendabledying($cal(D)$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $alpha_0$, $Alpha$)$, $v_c$) \
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#ov($eta$)$)$)
    ::= #kw("true") \
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$) \
  & quad ::= #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha_c$, $v_c$) \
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
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avdsb($alpha^?$, $tau_0$, $tau$)$)
    ::= #kw("true") \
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
      (#phas_type($cal(D)$, $Delta$, $Gamma$, $emptyset$, $v_c$, $tau_p$) \
  & quad quad quad and #jforgetv($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("true")$, $v_c$))) \
  & quad quad and ((Gamma tack.r #ldead($beta_0$)) arrow.r.double
      #pendablesource($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#platest($tau_f$, $tau_s$)$)) \
  & quad quad and #pendabledying($cal(D)$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $alpha_0$, $Alpha$)$, $v_c$) \
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$, $#ov($eta$)$)$)
    ::= #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v_l$) \
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avgh($v$, $#ov($eta$)$)$)
    ::= #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v$) \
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
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon_k$)$, $#ov($eta$)$)$) \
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
    thin #pendabledying($cal(D)$, $Delta$, $Gamma$, $emptyset$, $v$)$],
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
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [EnlargeCyclicSets-Mutable],
      $#jread($Omega$, $pi_b$, $#avcmb($ell$, $Alpha_c$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$)
        quad #jread($Omega$, $pi_l$,
          $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$)$,
      $Alpha_c subset.eq Alpha'_c
        quad forall gamma^? in Alpha'_c, thin #plftvalid($Gamma$, $gamma^?$)$,
      $#jwrite($Omega$, $pi_b$,
          $#avcmb($ell$, $Alpha'_c$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$, $Omega_1$)
        quad #jwrite($Omega_1$, $pi_l$,
          $#avcml($#kw("vis")$, $ell$, $Alpha'_c$, $alpha^?$, $tau_f$, $tau_s$)$, $Omega'$)$,
      $#jenlargecyc($Gamma$, $Omega$, $Omega'$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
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
$sigma(Gamma)$ maps $sigma$ over the live, frozen and hidden lifetime sets and over
both endpoints of every constraint (including the hidden constraints). The notation $sigma(v)$ recursively maps
every lifetime stored directly in an #llbca value (including the initial lifetimes, the
hidden lists of ADT values and the retained lists) and every free lifetime of its
embedded BC types (bound lifetimes are left unchanged).
We write $#jrehide($Y$, $Omega$, $Omega'$)$ when $Omega'$ is $Omega$ where the hidden lists of some ADT
values have been replaced, where some retained lists have been replaced by sublists, and where
some values at typed hidden positions have been wrapped in ghost
holders $#avgh($v$, $#ov($eta$)$)$ with ${#ov($eta$)} subset.eq Y$. The typed hidden positions (which BC
places cannot reach) are the content of a CMB, the fields of a folded ADT value, the content of a VML,
an RL or a CRL, the content $v_b$ of an ARB and the part $v_l$ of an ARL. Reorg-Subtype-Exists simulates the BC rule of the same name: it hides
the lifetimes $Alpha$ (in the hidden lists of folded constructors, or only in BC types), reveals the hidden lifetimes
$Beta$ (which keep their names: Reorg-RenameHidden renames them beforehand if needed, and their
hidden constraints are replaced by constraints $C$ that entail them), and records the hidden
constraints $C_H$ needed by the constructors unfolded through shared borrows.
Reorg-RenameHidden renames a hidden (or dead) lifetime $eta$ to a fresh $eta'$ with
$sigma = {eta |-> eta', eta' |-> eta}$, using $#lsubstnl($sigma$, $Omega$)$, which is
$sigma(Omega)$ except that the layout annotations (the type $tau$ of $#avbot($v^?$, $tau$)$, the
type arguments of the ADT values whose $#kw("cons")$ is true and, in BC types, the bottom
annotations and the type arguments of unfolded constructors) are left unchanged. The notation $sigma(Omega)$ applies this operation to every bound value,
while preserving binders, frames and loan identifiers.
Reorg-UnwrapGhost only unwraps a ghost holder whose list no typing of an enclosing typed hidden
position uses: $#pghostunused($cal(D)$, $Delta$, $Omega$, $pi$, $Omega'$)$ holds if, for every
typed hidden position $pi_c$ that is a prefix of $pi$ (possibly $pi$ itself),
$
  forall c, c', Gamma', Alpha', tau. thin & #jread($Omega$, $pi_c$, $c$)
    and #jread($Omega'$, $pi_c$, $c'$)
    and #phas_type($cal(D)$, $Delta$, $Gamma'$, $Alpha'$, $c$, $tau$) \
  & arrow.r.double #phas_type($cal(D)$, $Delta$, $Gamma'$, $Alpha'$, $c'$, $tau$).
$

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
      $#palpha_not_in($alpha$, $Gamma$) quad alpha in.not #plftsnl($Omega$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma union {alpha}$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-AddConstraint],
      $#tobc($Gamma$) tack.r alpha quad #tobc($Gamma$) tack.r beta$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma union {alpha <= beta}$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-AddHiddenConstraint],
      $#tobc($Gamma$) tack.r lambda quad eta in #lhidden($Gamma$)$,
      $#phcvalid($Gamma union {lambda <= eta}$, $Omega$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma union {lambda <= eta}$, $Omega$)$,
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
      name: [Reorg-RenameHidden],
      $(eta in #lhidden($Gamma$) or eta in.not Gamma) quad eta' in.not #plfts($Gamma$) union #plfts($Omega$)$,
      $sigma = {eta |-> eta', eta' |-> eta}
        quad sigma(Gamma) = Gamma' quad #lsubstnl($sigma$, $Omega$) = Omega'$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-UnwrapGhost],
      $#jread($Omega$, $pi$, $#avgh($v$, $#ov($eta$)$)$)
        quad {#ov($eta$)} inter #plftsnl($#tobc($v$)$) = emptyset$,
      $#jwrite($Omega$, $pi$, $v$, $Omega'$)$,
      $#pghostunused($cal(D)$, $Delta$, $Omega$, $pi$, $Omega'$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-Subtype],
      $#jsubenv($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
      $forall (#ebinding($b$, $v$)) in Omega', thin #jallvalid($Gamma$, $v$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Reorg-Subtype-Exists],
      $Alpha subset.eq #tobc($Gamma$).#kw("live") quad Alpha inter Gamma.#kw("frozen") = emptyset$,
      $forall (alpha <= beta) in #tobc($Gamma$).#kw("constraints"), thin
        alpha != beta arrow.r.double alpha in.not Alpha and beta in.not Alpha$,
      $Beta subset.eq #lhidden($Gamma$)
        quad C subset.eq {lambda <= beta | lambda in #tobc($Gamma$).#kw("live") without Alpha, beta in Beta}$,
      $C_H subset.eq {lambda <= eta | lambda in #tobc($Gamma$).#kw("live") without Alpha,
        eta in #lhidden($Gamma$) without Beta}$,
      $#jrehide($Alpha union Beta$, $Omega$, $Omega_1$)$,
      $Gamma_1 = #lxtriple($#lextendc($Gamma$, $C union C_H$)$, $Alpha union Beta$, $emptyset$)
        quad #jsubenv($cal(D)$, $Delta$, $Gamma_1$, $Omega_1$, $Omega'$)$,
      $Gamma'' = {#kw("live") = Gamma.#kw("live"), thin
        #kw("frozen") = Gamma.#kw("frozen"), thin
        #kw("hidden") = (#lhidden($Gamma$) without Beta) union Alpha,$,
      $#kw("constraints") = {(alpha <= beta) in Gamma.#kw("constraints") |
        beta in.not Beta and (alpha = beta arrow.r.double alpha in.not Alpha)}
        union C union C_H}$,
      $forall (lambda <= beta) in Gamma.#kw("constraints"), thin beta in Beta arrow.r.double
        Gamma'' tack.r lambda <= beta$,
      $forall (#ebinding($b$, $v$)) in Omega', thin #jallvalid($Gamma''$, $v$)
        quad #phiddenwf($cal(D)$, $Gamma''$, $Omega'$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma''$, $Omega'$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Reorg-EnlargeCyclicSets],
      $#jenlargecyc($Gamma$, $Omega$, $Omega'$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Reorg-EndLifetimes],
      $#pendablelifetimectx($Gamma$, $Alpha$) quad Alpha inter #lhidden($Gamma$) = emptyset$,
      $#pendabledyingenv($cal(D)$, $Delta$, $#lkill($Gamma$, $Alpha$)$, $Omega$)$,
      $#jreorgend($cal(D)$, $Delta$, $#lkill($Gamma$, $Alpha$)$, $Omega$, $Omega_e$)$,
      $#pnolft($#lkill($Gamma$, $Alpha$)$, $Omega_e$)
        quad #pclosedcycles($Omega_e$)
        quad #jend($cal(D)$, $#lkill($Gamma$, $Alpha$)$, $Omega_e$, $Omega'$)$,
      $Gamma' = #lkill($Gamma$, $Alpha$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$,
        $Gamma'$, $Omega'$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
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
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Reorg-AddIfThenElse-True],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $w$, $pi$)
        quad #punghost($w$) = #avliteral($#kw("transparent")$, $#lltrue$, symbol: $#psome($(s, #kw("vis"))$)$)
        quad #jplaceg($Gamma$, $Omega$, $p'$, $#kmut$, $v$, $pi'$)$,
      $#jcompat($cal(D)$, $#tobc($v$)$, $tau'$)
        quad #jallvalid($Gamma$, $tau'$)
        quad #pwellformed($cal(D)$, $#tobc($Delta$)$, $tau'$)$,
      $#jwrite($Omega$, $pi'$, $#avite($s$, $#lltrue$, $v$, $tau'$, $tau'$)$, $Omega'$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Reorg-AddIfThenElse-False],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $w$, $pi$)
        quad #punghost($w$) = #avliteral($#kw("transparent")$, $#llfalse$, symbol: $#psome($(s, #kw("vis"))$)$)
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
          $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#ov($eta$)$)$)$,
      $#jwrite($Omega$, $pi$,
        $#avdmb($emptyset$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#ov($eta$)$)$, $Omega'$)$,
      $#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-DeadSharedBorrow],
      $#jread($Omega$, $pi$,
          $#avdsb($alpha^?$, $tau_0$, $tau$)$)$,
      $#jwrite($Omega$, $pi$,
        $#avdsb($emptyset$, $tau_0$, $tau$)$, $Omega'$)$,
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
        $#avdsb($emptyset$, $tau_0$, $tau$)$, $Omega'$)$,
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
          $#avdmb($emptyset$, $tau_(p,0)$, $tau_p$, $#psharedcore($v_c$)$, $#tobc($v_c$)$, $#phiddenof($v_c$)$)$,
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
      name: [ReorgEnd-CyclicMutableBorrow],
      $#jread($Omega$, $pi_b$, $#avcmb($ell$, $Alpha_c$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$)
        quad #jread($Omega$, $pi_l$,
          $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$)
        quad #kw("disjoint") (pi_b, pi_l)$,
      $#jwrite($Omega$, $pi_b$,
          $#avdmb($emptyset$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#phiddenof($v_c$)$)$,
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
          $beta_l^?$, $#platest($tau_(f,l)$, $tau_(s,l)$)$, $v'_l$, $#phiddenof($v_c$)$)
        thin #kw("else") thin #avgh($v'_l$, $#phiddenof($v_c$)$)$,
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
          $beta_l^?$, $#platest($tau_(f,l)$, $tau_(s,l)$)$, $v'_l$, $#phiddenof($v_c$)$)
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
        $#avgh($#avml($#kw("vis")$, $ell$, $beta_0$, $beta$, $tau_f$, $tau_s$)$, $#phiddenof($v_c$)$)$, $Omega_1$)$,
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
        $#avdmb($emptyset$, $tau_(b,0)$, $tau_b$, $tau_p$, $#platest($tau_p$, $tau'_s$)$, $[]$)$, $v'_c$)$,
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
        $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$, $#ov($eta$)$)$)$,
      $alpha'^? = #pendc($Gamma$, $alpha^?$)$,
      $beta'^? = #pendc($Gamma$, $beta^?$)$,
      $#jwrite($Omega$, $pi$,
        $#avarl($alpha'^?$, $tau_p$, $tau_c$, $beta'^?$, $tau_f$, $v_l$, $#ov($eta$)$)$, $Omega'$)$,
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
      grid.cell(x: 0, colspan: 2,
      $ #nrule(
        name: [EqModComp-Literal],
        $$,
        $#prawcyclicrepr($cal(D)$,
          $#avliteral($#kw("transparent")$, $l i t$, symbol: $(s, #kw("vis"))^?$)$,
          $#avliteral($#kw("transparent")'$, $l i t$, symbol: $(s, #kw("vis"))^?$)$)$,
      ) $),
      grid.cell(x: 0, colspan: 2,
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
      grid.cell(x: 0, colspan: 2,
      $ #nrule(
        name: [EqModComp-MutableLoan],
        $#jcompat($cal(D)$, $tau_f$, $tau'_f$)$,
        $forall tau in tau'_s, #jcompat($cal(D)$, $tau'_f$, $tau$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$,
          $#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau'_f$, $tau'_s$)$)$,
      ) $),
      grid.cell(x: 0, colspan: 2,
      $ #nrule(
        name: [EqModComp-MutableBorrow],
        $#jcompat($cal(D)$, $tau_p$, $tau'_p$)$,
        $#prawcyclicrepr($cal(D)$, $v_c$, $v'_c$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v_c$)$,
          $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau'_p$, $v'_c$)$)$,
      ) $),
      grid.cell(x: 0, colspan: 2,
      $ #nrule(
        name: [EqModComp-DeadMutableBorrow],
        $#jcompat($cal(D)$, $tau_p$, $tau'_p$)$,
        $#jcompat($cal(D)$, $tau_c$, $tau'_c$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#ov($eta$)$)$,
          $#avdmb($alpha^?$, $tau_(p,0)$, $tau'_p$, $tau_(c,0)$, $tau'_c$, $#ov($eta$)$)$)$,
      ) $),
      grid.cell(x: 0, colspan: 2,
      $ #nrule(
        name: [EqModComp-CyclicMutableLoan],
        $#jcompat($cal(D)$, $tau_f$, $tau'_f$)$,
        $forall tau in tau'_s, #jcompat($cal(D)$, $tau'_f$, $tau$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$,
          $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau'_f$, $tau'_s$)$)$,
      ) $),
      grid.cell(x: 0, colspan: 2,
      $ #nrule(
        name: [EqModComp-CyclicMutableBorrow],
        $#jcompat($cal(D)$, $tau_p$, $tau'_p$)$,
        $#jcompat($cal(D)$, $tau_c$, $tau'_c$)$,
        $#prawcyclicrepr($cal(D)$, $v_c$, $v'_c$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$,
          $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau'_p$, $tau_(c,0)$, $tau'_c$, $v'_c$)$)$,
      ) $),
      grid.cell(x: 0, colspan: 2,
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
        $#jcompat($cal(D)$, $tau$, $tau'$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avdsb($alpha^?$, $tau_0$, $tau$)$,
          $#avdsb($alpha^?$, $tau_0$, $tau'$)$)$,
      ) $,
      grid.cell(x: 0, colspan: 2,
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
      grid.cell(x: 0, colspan: 2,
      $ #nrule(
        name: [EqModComp-ActivatedReservedBorrow],
        $#jcompat($cal(D)$, $tau_p$, $tau'_p$)
          quad #jcompat($cal(D)$, $tau_f$, $tau'_f$)$,
        $#prawcyclicrepr($cal(D)$, $v_b$, $v'_b$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)$,
          $#avarb($alpha^?$, $tau'_p$, $beta^?$, $tau'_f$, $v'_b$)$)$,
      ) $),
      grid.cell(x: 0, colspan: 2,
      $ #nrule(
        name: [EqModComp-CyclicReservedBorrow],
        $#jcompat($cal(D)$, $tau_p$, $tau'_p$)
          quad #jcompat($cal(D)$, $tau_f$, $tau'_f$)$,
        $forall tau in tau'_s, #jcompat($cal(D)$, $tau'_p$, $tau$)$,
        $#prawcyclicrepr($cal(D)$, $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$)$,
          $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau'_f$, $tau'_p$, $tau'_s$)$)$,
      ) $),
      grid.cell(x: 0, colspan: 2,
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
      grid.cell(x: 0, colspan: 2,
      $ #nrule(
        name: [EqModComp-ActivatedReservedLoan],
        $#jcompat($cal(D)$, $tau_p$, $tau'_p$)
          quad #jcompat($cal(D)$, $tau_c$, $tau'_c$)
          quad #jcompat($cal(D)$, $tau_f$, $tau'_f$)$,
        $#prawcyclicrepr($cal(D)$, $v_l$, $v'_l$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$, $#ov($eta$)$)$,
          $#avarl($alpha^?$, $tau'_p$, $tau'_c$, $beta^?$, $tau'_f$, $v'_l$, $#ov($eta$)$)$)$,
      ) $),
      $ #nrule(
        name: [EqModComp-Ghost],
        $#prawcyclicrepr($cal(D)$, $v$, $v'$)$,
        $#prawcyclicrepr($cal(D)$, $#avgh($v$, $#ov($eta$)$)$, $#avgh($v'$, $#ov($eta$)$)$)$,
      ) $,
      grid.cell(x: 0, colspan: 2,
      $ #nrule(
        name: [EqModComp-CyclicReservedLoan],
        $v = #avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$,
        $v' = #avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau'_f$, $tau'_s$, $v'_c$)$,
        $#jcompat($cal(D)$, $tau_f$, $tau'_f$)
          quad forall tau in tau'_s, #jcompat($cal(D)$, $tau'_f$, $tau$)$,
        $#prawcyclicrepr($cal(D)$, $v_c$, $v'_c$)$,
        $#prawcyclicrepr($cal(D)$, $v$, $v'$)$,
      ) $),
      grid.cell(x: 0, colspan: 2,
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
        $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
          quad forall j.
            #jcompat($cal(D)$, $tau_j$, $tau'_j$)
          quad #prawcyclicrepr($cal(D)$, $#ov($upsilon$)$, $#ov($upsilon'$)$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$,
            $#ov($tau_j$)$, $#ov($upsilon$)$, $#ov($eta$)$)$,
          $#avadt($Tau$, $n$, $#kw("cons")'$, $#ov($alpha'^?$)^?$,
            $#ov($tau'_j$)$, $#ov($upsilon'$)$, $#ov($eta$)$)$)$,
      ) $),
      grid.cell(x: 0, colspan: 2,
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
      grid.cell(x: 0, colspan: 2,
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
      grid.cell(x: 0, colspan: 2,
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
  & #pexpand($s$, $b$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#ov($eta$)$)$) ::= \
  & quad #avdmb($alpha^?$, $#pexpand($s$, $b$, $tau_(p,0)$)$, $#pexpand($s$, $b$, $tau_p$)$,
    $#pexpand($s$, $b$, $tau_(c,0)$)$, $#pexpand($s$, $b$, $tau_c$)$, $#ov($eta$)$) \
  & #pexpand($s$, $b$, $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$) ::= \
  & quad #avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $#pexpand($s$, $b$, $tau_f$)$, $#pexpand($s$, $b$, $tau_s$)$) \
  & #pexpand($s$, $b$, $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v$)$) ::= \
  & quad #avcmb($ell$, $Alpha_c$, $alpha^?$, $#pexpand($s$, $b$, $tau_(p,0)$)$, $#pexpand($s$, $b$, $tau_p$)$,
    $#pexpand($s$, $b$, $tau_(c,0)$)$, $#pexpand($s$, $b$, $tau_c$)$, $#pexpand($s$, $b$, $v$)$) \
  & #pexpand($s$, $b$, $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$) ::= \
  & quad #avvml($alpha_0$, $alpha$, $#pexpand($s$, $b$, $v$)$, $#pexpand($s$, $b$, $tau_f$)$, $#pexpand($s$, $b$, $tau_s$)$) \
  & #pexpand($s$, $b$, $#avfml($alpha^?$, $v$)$) ::= #avfml($alpha^?$, $#pexpand($s$, $b$, $v$)$) \
  & #pexpand($s$, $b$, $#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$)$) ::= \
  & quad #avsl($#kw("vis")$, $ell$, $alpha^?$, $#pexpand($s$, $b$, $v$)$) \
  & #pexpand($s$, $b$, $#avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$) ::= \
  & quad #avsb($ell$, $alpha_0$, $#pexpand($s$, $b$, $tau_0$)$, $alpha^?$, $#pexpand($s$, $b$, $tau$)$) \
  & #pexpand($s$, $b$, $#avdsb($alpha^?$, $tau_0$, $tau$)$) ::= \
  & quad #avdsb($alpha^?$, $#pexpand($s$, $b$, $tau_0$)$, $#pexpand($s$, $b$, $tau$)$) \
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
  & #pexpand($s$, $b$, $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v$, $#ov($eta$)$)$) ::= \
  & quad #avarl($alpha^?$, $#pexpand($s$, $b$, $tau_p$)$, $#pexpand($s$, $b$, $tau_c$)$, $beta^?$, $#pexpand($s$, $b$, $tau_f$)$, $#pexpand($s$, $b$, $v$)$, $#ov($eta$)$) \
  & #pexpand($s$, $b$, $#avgh($v$, $#ov($eta$)$)$) ::= #avgh($#pexpand($s$, $b$, $v$)$, $#ov($eta$)$) \
  & #pexpand($s$, $b$, $#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v$)$) ::= \
  & quad #avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $#pexpand($s$, $b$, $tau_f$)$, $#pexpand($s$, $b$, $tau_s$)$, $#pexpand($s$, $b$, $v$)$) \
  & #pexpand($s$, $b$, $#avbox($v$)$) ::= #avbox($#pexpand($s$, $b$, $v$)$) \
  & #pexpand($s$, $b$, $#avadt($Tau$, $n$, $#lltrue$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($v$)$, $#ov($eta$)$)$) ::= \
  & quad #avadt($Tau$, $n$, $#lltrue$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#pexpand($s$, $b$, $#ov($v$)$)$, $#ov($eta$)$) \
  & #pexpand($s$, $b$, $#avadt($Tau$, $n$, $#llfalse$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($v$)$, $#ov($eta$)$)$) ::= \
  & quad #avadt($Tau$, $n$, $#llfalse$, $#ov($alpha^?$)^?$, $#pexpand($s$, $b$, $#ov($tau$)$)$, $#pexpand($s$, $b$, $#ov($v$)$)$, $#ov($eta$)$) \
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
      alpha in Gamma.#kw("live") and beta in Gamma.#kw("live") \
  &#lhidden($Gamma$) subset.eq Gamma.#kw("live") and #lhidden($Gamma$) inter Gamma.#kw("frozen") = emptyset \
  &forall (alpha <= beta) in Gamma.#kw("constraints"), thin alpha in #lhidden($Gamma$)
    arrow.r.double beta in #lhidden($Gamma$).
$
That is, the hidden lifetimes are live, not frozen, and a hidden lifetime is the shorter
lifetime of a constraint only if the longer one is hidden too.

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
  #lfreezeall($Gamma$) ::= {& #kw("live") = Gamma.#kw("live"), thin
    #kw("frozen") = (Gamma.#kw("live") without #lhidden($Gamma$)) union Gamma.#kw("frozen"), \
  & #kw("constraints") = Gamma.#kw("constraints"), thin
    #kw("hidden") = #lhidden($Gamma$)}
$
(the hidden lifetimes are not frozen: the callee may reveal them, or rename them with
Reorg-SubstLifetimes).

The judgement $#jinstexistsv($Gamma$, $Omega$, $pi$, $Gamma'$, $Omega'$)$ simulates the
instantiation of the existential lifetimes of the constructor of the ADT value at $pi$ by
BC's _Eval-Match-Adt_: either the hidden lifetimes $#ov($eta_l$)$ of the value are revealed as the
lifetimes $#ov($gamma_l$)$ chosen by BC, after a renaming $sigma$ as in Reorg-RenameHidden (their hidden
constraints are replaced by constraints $C$ that entail them),
or the value is seen through a shared borrow and we record hidden constraints $C_H$. Both may record
further hidden constraints so that the result satisfies $#pshcclosed($Gamma'$, $Omega'$)$.
$#pstripret($Omega$, $X$)$ removes the lifetimes of $X$ from every retained list of $Omega$.

#figure(
  grid(
    columns: 1,
    row-gutter: 1.5em,
    $ #nrule(
      name: [InstExists-Reveal],
      $#jread($Omega$, $pi$, $#avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon$)$, $#ov($eta_l$)$)$)
        quad #ov($gamma_l$).#kw("length") = #ov($eta_l$).#kw("length")$,
      $sigma : #kw("Lifetime") arrow #kw("Lifetime") thin #kw("bijective")
        quad forall l. thin sigma(eta_l) = gamma_l
        quad forall lambda. thin (lambda in #lhidden($Gamma$) or lambda in.not Gamma) or sigma(lambda) = lambda$,
      $Gamma_0 = sigma(Gamma) quad Omega_0 = #lsubstnl($sigma$, $Omega$) quad #tobc($Omega_0$) = #tobc($Omega$)
        quad #jread($Omega_0$, $pi$, $#avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha'^?$)^?$, $#ov($tau'$)$, $#ov($upsilon'$)$, $#ov($gamma_l$)$)$)$,
      $C subset.eq {lambda <= gamma_l | lambda in #tobc($Gamma$).#kw("live"), l < #ov($gamma_l$).#kw("length")}$,
      $C_H subset.eq {lambda <= eta | lambda in #tobc($Gamma$).#kw("live"), eta in #lhidden($Gamma_0$) without {#ov($gamma_l$)}}$,
      $Gamma' = {#kw("live") = Gamma_0.#kw("live"), thin #kw("frozen") = Gamma_0.#kw("frozen"),$,
      $#kw("constraints") = {(alpha <= beta) in Gamma_0.#kw("constraints") | beta in.not {#ov($gamma_l$)}} union C union C_H,
        thin #kw("hidden") = #lhidden($Gamma_0$) without {#ov($gamma_l$)}}$,
      $forall (lambda <= gamma_l) in Gamma_0.#kw("constraints"). thin Gamma' tack.r lambda <= gamma_l$,
      $#jwrite($Omega_0$, $pi$, $#avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha'^?$)^?$, $#ov($tau'$)$, $#ov($upsilon'$)$, $[]$)$, $Omega_1$)
        quad Omega' = #pstripret($Omega_1$, ${#ov($gamma_l$)}$)$,
      $#pshcclosed($Gamma'$, $Omega'$) quad #phcvalid($Gamma'$, $Omega'$)$,
      $#jinstexistsv($Gamma$, $Omega$, $pi$, $Gamma'$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [InstExists-View],
      $#jread($Omega$, $pi$, $#avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon$)$, $#ov($eta_l$)$)$)$,
      $C_H subset.eq {lambda <= eta_l | lambda in #tobc($Gamma$).#kw("live"), l < #ov($eta_l$).#kw("length")}$,
      $C'_H subset.eq {lambda <= eta | lambda in #tobc($Gamma$).#kw("live"), eta in #lhidden($Gamma$)}$,
      $Gamma' = #lextendc($Gamma$, $C_H union C'_H$)
        quad #pshcclosed($Gamma'$, $Omega$) quad #phcvalid($Gamma'$, $Omega$)$,
      $#jinstexistsv($Gamma$, $Omega$, $pi$, $Gamma'$, $Omega$)$,
    ) $,
  ),
  caption: [#llbca instantiation of the existential lifetimes],
) <fig-llbca-inst-exists>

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
embedded BC types (all occurrences: initial lifetimes, hidden and retained lists, layout annotations).
We write $#plftsnl($x$)$ for the lifetimes of $#plfts($x$)$ that occur outside layout annotations (the type
$tau$ of $#avbot($v^?$, $tau$)$, the type arguments of the ADT values whose $#kw("cons")$ is true and, in BC
types, the bottom annotations and the type arguments of unfolded constructors).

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
($#preplacedead($Gamma_0$, $gamma$, $tau_j$)$, as in BC's _Subtype-FnPtr_). After the call, we allow
a reorganization to go back to a lifetime context whose BC view is that of the original lifetime
context $Gamma$ (in practice: we end $gamma$).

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
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Eval-Continue],
      $$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n$,
        $#econtinue($m$)$,
        $#ostate($#rcontinue($m$)$, $Gamma$, $Omega$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Eval-Assign],
      $#jevalg($cal(D)$, $Delta$, $Gamma$, $Omega$, $r v$, $v_"rv"$, $Gamma_1$, $Omega_1$)
        quad #jplaceg($Gamma_1$, $Omega_1$, $p$, $#kmut$,
          $v_"dest"$, $pi_"dest"$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma_1$, $emptyset$, $#kw("false")$, $v_"dest"$)
        quad #jcompat($cal(D)$, $v_"rv"$, $v_"dest"$)$,
      $#poverwritable($(\_ |-> v_"rv", Omega_1)$, $v_"dest"$)$,
      $#jwrite($Omega_1$, $pi_"dest"$, $v_"rv"$, $Omega_2$)
        quad Omega' = #epushanon($Omega_2$, $v_"dest"$)$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n$,
        $#eassign($p$, $r v$)$, $#ostate($#runit$, $Gamma_1$, $Omega'$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Eval-Assign-Abort],
      $#jevalabort($cal(D)$, $Delta$, $Gamma$, $Omega$, $r v$)$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n$,
        $#eassign($p$, $r v$)$, $#oabort$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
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
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Eval-Switch-Branch],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $w$, $pi$)
        quad #punghost($w$) = #avliteral($#kw("transparent")$, $l i t_i$, symbol: $(s, #kw("vis"))^?$)
        quad #jevalblockfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n$,
          $b_i$, $o$)$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n$,
        $#eswitch($p$, $| #ov($l i t_i arrow.r b_i$)$,
          $(| \_ arrow.r b_"other")^?$)$, $o$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Eval-Switch-Fallback],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $w$, $pi$)
        quad #punghost($w$) = #avliteral($#kw("transparent")$, $l i t$, symbol: $(s, #kw("vis"))^?$)
        quad forall i, thin l i t_i != l i t$,
      $#jevalblockfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n$,
        $b_"other"$, $o$)$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n$,
        $#eswitch($p$, $| #ov($l i t_i arrow.r b_i$)$,
          $| \_ arrow.r b_"other"$)$, $o$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Eval-Match],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$,
        avadt($Tau$, $c$, $#kw("cons")$, $#ov($alpha^?$)^?$,
          $#ov($tau$)$, $#ov($v$)$, $#ov($eta$)$), $pi$)
        quad n_l = c$,
      $#jinstexistsv($Gamma$, $Omega$, $pi$, $Gamma_l$, $Omega_1$)
        quad #jrefine($cal(D)$, $Delta$, $Gamma_l$, $Omega_1$, $Omega_l$)$,
      $#jevalblockfuel($cal(D)$, $Delta$, $Gamma_l$, $Omega_l$, $n$, $b_l$, $o$)$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n$,
        $#ematch($p$, $| #ov($#dcons($Tau$, $n_l$) arrow.r b_l$)$)$, $o$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Eval-Loop-OutOfFuel],
      $$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $0$, $#eloop($b$)$,
        $#ooutoffuel$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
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
    grid.cell(x: 0, colspan: 2,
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
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Eval-Call-OutOfFuel],
      $$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $0$,
        $#ecall($p$, $f$, $#ov($alpha$)$, $#ov($tau$)$, $#ov($o p$)$)$,
        $#ooutoffuel$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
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
      $#jevalblockfuel($cal(D)$, $Delta$, $Gamma_1$, $Omega_e$, $n$,
        $#tsubst($sigma$, $#dfield($f_d$, "body")$)$,
        $#ostate($#rreturn$, $Gamma'$, $Omega'_1$)$)
        quad #jlftctxle($#tobc($Gamma'$)$, $#tobc($Gamma_1$)$)$,
      $#jplaceg($Gamma'$, $Omega'_1$, $#xout$, $#kmut$, $v_o$, $pi_o$)
        quad #jsubv($cal(D)$, $Delta$, $Gamma'$, $emptyset$,
          $#loansOf($Omega'_1$)$, $v_o$, $v_"out"$)
        quad #jwrite($Omega'_1$, $pi_o$, $v_"out"$, $Omega'_2$)$,
      $forall (#ebinding($b$, $v$)) in #ebindings($#ecurframe($Omega'_2$)$),
        thin #poverwritable($Omega'_2$, $v$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma'$, $Omega'_2$, $#emove($#xout$)$,
        $v_"m"$, $Omega'_3$)$,
      $forall (#ebinding($b$, $v$)) in #ebindings($#ecurframe($Omega'_3$)$),
        thin #jforgetv($cal(D)$, $Delta$, $Gamma'$, $emptyset$,
          $#kw("false")$, $v$)$,
      $Omega'_4 = #epopframe($Omega'_3$)
        quad Gamma_r = #lwithhidden($Gamma$, $Gamma'$)
        quad #jplaceg($Gamma_r$, $Omega'_4$, $p$, $#kmut$,
          $v_"dest"$, $pi_"dest"$)
        quad #jcompat($cal(D)$, $v_"m"$, $v_"dest"$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma_r$, $emptyset$, $#kw("false")$,
          $v_"dest"$)$,
      $#poverwritable($(\_ |-> v_"m", Omega'_4)$, $v_"dest"$)$,
      $#jwrite($Omega'_4$, $pi_"dest"$, $v_"m"$, $Omega'_5$)
        quad Omega'' = #epushanon($Omega'_5$, $v_"dest"$)$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega_0$, $n + 1$,
        $#ecall($p$, $f$, $#ov($alpha_i$)$, $#ov($tau_j$)$, $#ov($o p_k$)$)$,
        $#ostate($#runit$, $Gamma_r$, $Omega''$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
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
      $#jevalblockfuel($cal(D)$, $Delta$, $Gamma_1$, $Omega_e$, $n$,
        $#tsubst($sigma$, $#dfield($f_d$, "body")$)$, $o$)
        quad #oisabort($o$) or #oisoutoffuel($o$)$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega_0$, $n + 1$,
        $#ecall($p$, $f$, $#ov($alpha_i$)$, $#ov($tau_j$)$, $#ov($o p_k$)$)$, $o$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Eval-CallPtr-OutOfFuel],
      $$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $0$,
        $#ecallptr($p$, $o p_f$, $#ov($alpha$)$, $#ov($o p$)$)$, $#ooutoffuel$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Eval-CallPtr-Body-Return],
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma_0$, $Omega_r$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma_0$, $Omega_r$, $o p_f$,
        $#avfnptr($f$, $#ov($tau_j$)$, $tau_"fn"$, $tau_("fn",0)$)$, $Omega_0$)
        quad #jlftlive($Gamma_0$, $gamma$)$,
      $#dlookup($cal(D)$, $f$) = f_d
        quad m = #ov($o p_k$).#kw("length") = #dfield($f_d$, "inputs").#kw("length")$,
      $#ov($tau_j$).#kw("length") = #dfield($f_d$, "typeVars").#kw("length")$,
      $forall i, thin #jlftlive($Gamma_0$, $sigma(#dat($f_d$, "lifetimes", $i$))$)
        quad forall j, thin sigma(#dat($f_d$, "typeVars", $j$)) =
          #preplacedead($Gamma_0$, $gamma$, $tau_j$)$,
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
      $#jevalblockfuel($cal(D)$, $Delta$, $Gamma_1$, $Omega_e$, $n$,
        $#tsubst($sigma$, $#dfield($f_d$, "body")$)$,
        $#ostate($#rreturn$, $Gamma'$, $Omega'_1$)$)
        quad #jlftctxle($#tobc($Gamma'$)$, $#tobc($Gamma_1$)$)$,
      $#jplaceg($Gamma'$, $Omega'_1$, $#xout$, $#kmut$, $v_o$, $pi_o$)
        quad #jsubv($cal(D)$, $Delta$, $Gamma'$, $emptyset$,
          $#loansOf($Omega'_1$)$, $v_o$, $v_"out"$)
        quad #jwrite($Omega'_1$, $pi_o$, $v_"out"$, $Omega'_2$)$,
      $forall (#ebinding($b$, $v$)) in #ebindings($#ecurframe($Omega'_2$)$),
        thin #poverwritable($Omega'_2$, $v$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma'$, $Omega'_2$, $#emove($#xout$)$,
        $v_"m"$, $Omega'_3$)$,
      $forall (#ebinding($b$, $v$)) in #ebindings($#ecurframe($Omega'_3$)$),
        thin #jforgetv($cal(D)$, $Delta$, $Gamma'$, $emptyset$,
          $#kw("false")$, $v$)$,
      $Omega'_4 = #epopframe($Omega'_3$)
        quad Gamma_r = #lwithhidden($Gamma_0$, $Gamma'$)
        quad #jplaceg($Gamma_r$, $Omega'_4$, $p$, $#kmut$,
          $v_"dest"$, $pi_"dest"$)
        quad #jcompat($cal(D)$, $v_"m"$, $v_"dest"$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma_r$, $emptyset$, $#kw("false")$,
          $v_"dest"$)$,
      $#poverwritable($(\_ |-> v_"m", Omega'_4)$, $v_"dest"$)$,
      $#jwrite($Omega'_4$, $pi_"dest"$, $v_"m"$, $Omega'_5$)
        quad Omega'_6 = #epushanon($Omega'_5$, $v_"dest"$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma_r$, $Omega'_6$, $Gamma''$, $Omega''$)
        quad #tobc($Gamma''$) = #tobc($Gamma$)$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n + 1$,
        $#ecallptr($p$, $o p_f$, $#ov($alpha_l$)$, $#ov($o p_k$)$)$,
        $#ostate($#runit$, $Gamma''$, $Omega''$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Eval-CallPtr-Body-Stop],
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma_0$, $Omega_r$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma_0$, $Omega_r$, $o p_f$,
        $#avfnptr($f$, $#ov($tau_j$)$, $tau_"fn"$, $tau_("fn",0)$)$, $Omega_0$)
        quad #jlftlive($Gamma_0$, $gamma$)$,
      $#dlookup($cal(D)$, $f$) = f_d
        quad m = #ov($o p_k$).#kw("length") = #dfield($f_d$, "inputs").#kw("length")$,
      $#ov($tau_j$).#kw("length") = #dfield($f_d$, "typeVars").#kw("length")$,
      $forall i, thin #jlftlive($Gamma_0$, $sigma(#dat($f_d$, "lifetimes", $i$))$)
        quad forall j, thin sigma(#dat($f_d$, "typeVars", $j$)) =
          #preplacedead($Gamma_0$, $gamma$, $tau_j$)$,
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
      $#jevalblockfuel($cal(D)$, $Delta$, $Gamma_1$, $Omega_e$, $n$,
        $#tsubst($sigma$, $#dfield($f_d$, "body")$)$, $o$)
        quad #oisabort($o$) or #oisoutoffuel($o$)$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n + 1$,
        $#ecallptr($p$, $o p_f$, $#ov($alpha_l$)$, $#ov($o p_k$)$)$, $o$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Eval-Switch-Symbolic],
      $#jplaceg($Gamma$, $#tobc($Omega$)$, $p$, $#kimmut$,
        $#tsymb($s$, $#tbool$)$, $pi_"BC"$)$,
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $w$, $pi$)
        quad #punghost($w$) = #avliteral($#kw("transparent")$, $c : #tbool$, symbol: $(s', #kw("vis"))^?$)$,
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
invariant, not stated in this document apart from its conjuncts $#phiddenwf($cal(D)$, $Gamma$, $Omega$)$,
$#phcvalid($Gamma$, $Omega$)$, $#pshcclosed($Gamma$, $Omega$)$ and $#pcyccovered($Gamma$, $Omega$)$
(@sec-llbca-lifetime-contexts),
$nu(s)$ (resp. $nu(b)$) for the application of a substitution $nu$ over symbolic
identifiers to a statement (resp. a block), and $#symbof($s$)$ (resp. $#symbof($b$)$)
for the set of symbolic identifiers occurring in it. BC runs in the BC view $#tobc($Gamma$)$ of the
#llbca lifetime context $Gamma$ (@sec-llbca-lifetime-contexts).
An #llbca outcome simulates a BC outcome set $#kw("Out")$ when:
$
  #kw("out_sim")_(cal(D), Delta)(#kw("Out"), #oabort) &::= #kw("true") \
  #kw("out_sim")_(cal(D), Delta)(#kw("Out"), #ooutoffuel) &::= #kw("true") \
  #kw("out_sim")_(cal(D), Delta)(#kw("Out"), #ostate($r$, $Gamma'$, $Omega'$)) &::=
    #kw("sim_inv") (cal(D), Delta, Gamma', Omega') and \
  & quad exists sigma'. thin #kw("injective") thin sigma' and
    #ostate($r$, $#tobc($Gamma'$)$, $#tobc($Omega'$, sigma: $sigma'$)$) in #kw("Out")
$

*Theorem (statement simulation).*
Given a well-formed declaration context $cal(D)$ such that $#jdeclsborrowcheck($cal(D)$)$:
$
  forall Delta, Gamma, n, Omega, s. thin
  #symbof($s$) = emptyset arrow.r.double
  forall nu. thin #kw("injective") thin nu arrow.r.double
  #kw("sim_inv") (cal(D), Delta, Gamma, Omega) arrow.r.double \
  forall #kw("Out"). thin
  #jevalstmt($cal(D)$, $#tobc($Delta$)$, $#tobc($Gamma$)$, $#tobc($Omega$, sigma: $nu$)$,
    $nu(s)$, $#kw("Out")$) arrow.r.double \
  exists o. thin
    #jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n$, $s$, $o$) and
    #kw("out_sim")_(cal(D), Delta)(#kw("Out"), o).
$

*Theorem (block simulation).*
Given a well-formed declaration context $cal(D)$ such that $#jdeclsborrowcheck($cal(D)$)$:
$
  forall Delta, Gamma, n, Omega, b. thin
  #symbof($b$) = emptyset arrow.r.double
  forall nu. thin #kw("injective") thin nu arrow.r.double
  #kw("sim_inv") (cal(D), Delta, Gamma, Omega) arrow.r.double \
  forall #kw("Out"). thin
  #jevalblock($cal(D)$, $#tobc($Delta$)$, $#tobc($Gamma$)$, $#tobc($Omega$, sigma: $nu$)$,
    $nu(b)$, $#kw("Out")$) arrow.r.double \
  exists o. thin
    #jevalblockfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n$, $b$, $o$) and
    #kw("out_sim")_(cal(D), Delta)(#kw("Out"), o).
$
