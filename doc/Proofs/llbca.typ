#import "../helpers.typ": *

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
    & #avdmb($alpha^?$, $tau_("promise",0)$, $tau_"promise"$, $tau_("cur",0)$, $tau_"cur"$) && "dead mutable borrow" \
    & #avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $(#ov($tau_f^i$))$) && "cyclic mutable loan" \
    & #avcmb($ell$, $Alpha_c$, $beta^?$, $tau_("promise",0)$, $tau_"promise"$, $tau_("cur",0)$, $tau_"cur"$, $v_"cur"$) && "cyclic mutable borrow" \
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
    & #avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$)
      && "activated reserved-loan" \
    & #avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)
      && "cyclic reserved loan" \
    & #avbox($v$) && "box" \
    & #avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon$)$) && "ADT (or constructor application)" \
    & #avbot($v^?$, $tau$) && "bottom (with an optional value)" \
    & #avfnptr($f$, $#ov($tau$)$, $tau_"fn"$, $tau_("fn",0)$) && "function pointer" \
    & #avite($s$, $b$, $v$, $tau_(i,0)$, $tau$) && "conditional value" \
$

$
  v_"lit" ::= (#kw("transparent"), l i t) \
  l i t ::= #lltrue | #llfalse | n_(sans("u32")) | n_(sans("i32")) | ...
$

where $ell$ is a unique loan identifier, $alpha_0, alpha$ are lifetimes, and
$alpha^? ::= alpha | emptyset$ is an optional lifetime. Both VML lifetime
fields are concrete lifetimes. As in BC (see the ⚠ convention of the BC grammar), the notations $alpha$, $beta$
(resp. $alpha^?$, $beta^?$), with or without decorations, designate free lifetimes
(resp. optional free lifetimes), except in the syntax for function pointer creation;
bound lifetimes only appear inside the BC types. The notations $kappa$ and $kappa^?$ (with or
without decorations) designate a lifetime, resp. an optional lifetime, that may be free or
bound. We only open the binders of a
function pointer when a definition needs to; otherwise, definitions recurse structurally
through function pointers and write $kappa^?$ for the lifetimes they inspect, which may be
bound (e.g. the frozenness $#jallfrozen($Gamma$, $tau$)$ of the BC types of the type-variable
context, @sec-llbca-tyvar-ctx).

Here $l i t$ is a concrete literal and $#kw("transparent")$ is a boolean:
BC sees the singleton $l i t$ when it is true, and the ordinary scalar type
$tau_(l i t)$ otherwise. The optional pair $(s, #kw("vis"))^?$ stores an identity $s$:
$#kw("vis")$ controls whether we toBC should retain it.
In $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$, $b$ records
which conditional branch contains the actual value $v$; $tau$ is the other
branch's BC type and $tau_(i,0)$ its initial view, unchanged by subtyping
(well-formed values satisfy $tau_(i,0) ssubtype tau$ in the mixed shared subtyping of
$Gamma$, see _Well-formedness and ghost lifetimes_ below). We overload $#symbof($v$)$ to collect symbolic identifiers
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

An ADT value #avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon$)$) carries:
- $Tau$: the type identifier, and $n$: the constructor index;
- $#kw("cons")$: a boolean recording whether the value must be seen in BC as a
  folded ADT or as an unfolded constructor application;
- $#ov($alpha^?$)^? ::= #pnone | #psome($#ov($alpha^?$)$)$: an optional list of optional lifetime arguments;
- $#ov($tau$)$: type arguments, used only for layout when $#kw("cons")$ is true;
- $#ov($upsilon$)$: the field values.

Mutable and virtual mutable loans store a base future type followed by the
successive future-type snapshots produced by subtyping. The snapshots form a
subtype sequence, whose steps are read in the mixed subtyping $tack.r_"ghost"$ of the lifetime
context $Gamma$ at the link polarity $plus.minus Gamma$ (see _Well-formedness and ghost lifetimes_
below):
$
  #psubtype_sequence($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau$, $[]$) &::= top \
  #psubtype_sequence($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau$, $tau' :: tau_s$)
    &::= #jsubmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau$, $tau'$, p: $plus.minus Gamma$)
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
(resp. $tau_f <= tau_(f,0)$, at the polarity $plus.minus Gamma$) in the mixed subtyping of $Gamma$.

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
mutable borrow $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$)$ retains its
optional lifetime and exact BC promise/current types, together with pinned
initial promise/current views $tau_(p,0)$ and $tau_(c,0)$, unchanged by subtyping;
cyclic mutable borrows carry the same pins. A dead shared borrow
$#avdsb($alpha^?$, $tau_0$, $tau$)$ similarly retains its optional lifetime and
exact BC type, together with a pinned initial view $tau_0$. Well-formed values
satisfy $tau_p <= tau_(p,0)$ (DMB, CMB) in the mixed subtyping of $Gamma$,
$tau_0 ssubtype tau$ (SB, DSB) in the mixed shared subtyping of $Gamma$ at the polarity
$plus.minus Gamma$ (RC-18, see _Definition (shared subtyping of an #llbca value as a BC type)_), and
$tau_(c,0) ssubtype^"fn" tau_c$ (DMB, CMB) in the core comparison of $Gamma$ (defined after
$#psharedcore($v$)$): the pinned core fixes the shared view of the borrowed value outside
function-pointer types, a function pointer being checked through its own pins. A retained nonempty
lifetime is temporary during lifetime-ending reorganization and is replaced
by $emptyset$ before that phase completes.

*Function pointers:*
A function pointer $#avfnptr($f$, $#ov($tau_j$)$, $tau_"fn"$, $tau_("fn",0)$)$ stores the
function $f$, its type arguments, its visible type $tau_"fn"$ (the BC type,
which may bind lifetimes) and its initial visible type $tau_("fn",0)$, which
subtyping does not change, on which the shared views of the pointer are anchored, and which
carries its own pin. The lifetime parameters of $f$ are
chosen when calling the pointer, so the value does not store lifetime arguments. The
well-formedness of a function pointer (clause FnPtr of $#box[#raw("wf_value")]$ below) maintains
that $tau_"fn"$ and $tau_("fn",0)$ are function-pointer types, each _pinned_
($#ppin($cal(D)$, $Delta$, $Gamma$, $f$, $#ov($tau_j$)$, $tau$, $#kw("allowDead")$)$, defined
below): a polarized shared supertype (polarity $plus.minus$, paragraph _Mixed judgements_ of @sec-llbca-statements) of some
re-instantiation of the signature of $f$, which instantiates the lifetime parameters of $f$
with optional lifetimes $#ov($kappa^?$)$ (free, $emptyset$ once ended, or bound by the view),
names the binders of the view by fresh lifetimes $#ov($beta$)$, and may replace the lifetimes of the type
arguments (and $emptyset$) that are dead in $#lkill($Gamma$, $#lghosts($Gamma$)$)$ by
$emptyset$ or by a ghost, independently at each occurrence; that this signature and the type arguments are callable, reading
$emptyset$ as live ($#pcallableat($#kw("lft_valid")$, $cal(D)$, $#tobc($Delta$)$, $Gamma$,
$tau$)$, defined below). The two pins are independent, so that either may be re-chosen when
lifetimes end. The clause also asks that
the type arguments satisfy the move and forget clauses of $f$. Finally, for every lifetime
$gamma$ fresh for $Gamma$ and every type argument $tau_j$, the collapse
$tau'_j = #pcollapse($Gamma'$, $gamma$, $tau_j$)$ (see _Eval-CallPtr-Body-Return_) of $tau_j$ in
$Gamma' = #lextend($Gamma$, $#ov($beta'$)$, $#topen($#ov($beta'$)$, $C_0$)$)$, where
$tau_("fn",0) = #tfnptr($n$, $C_0$, $#ov($tau'_k$)$, $tau'$)$ and $#ov($beta'$)$ are fresh, is
well formed and satisfies the move and forget clauses of $f$ for $j$, as BC's _Eval-Call_
requires for a call of $f$ at these type arguments, the forget clause being checked under
$Gamma'_gamma$, which adds $gamma$ to $Gamma'$ below every live lifetime of $Gamma'$. The type
argument is first ended in $Gamma'$, and the resulting $emptyset$, including those of the
lifetimes which had already ended, are then all replaced by $gamma$ (neither substitution is
applied inside the layout annotations, as in #box[EndValue-FnPtr]): a lifetime killed by the
constraints $C_0$ is thus treated as it will be once it has ended. At a call, the extension
kills none of the lifetimes occurring in the (callable) type arguments: they are live and the
opened constraints are satisfied by the live lifetime arguments of the call. $gamma$ is added
after the extension, so that $C_0$ cannot end it. Together, these make the condition stable
when lifetimes end and when constraints are added. The premises of _Rv-FnPtr_ establish these
invariants.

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

*Well-formedness and ghost lifetimes:*
The well-formedness of values, of environments and of type-variable contexts (below,
@sec-llbca-environments and @sec-llbca-tyvar-ctx) is stated in a lifetime context $Gamma$
which may contain ghost lifetimes (see _Lifetime contexts and ghost lifetimes_,
@sec-llbca-statements). Every conjunct comparing types is read in the mixed judgements
$tack.r_"ghost"$ of $Gamma$ (_Mixed judgements_, @sec-llbca-statements): its lifetime skeleton
in $Gamma$, and the comparisons between function-pointer types inside it in the typing context
$#lghost($Gamma$)$, in which the ghosts have ended. This covers a pinned view ($tau_0$,
$tau_(p,0)$, $tau_(c,0)$, $tau_(f,0)$, $tau_(i,0)$) against the current one, the
retained content of a cyclic mutable borrow against its current type, a borrow against its loan
(the links of @sec-llbca-environments), a payload or a field against the type at which it is
stored (the payload of a virtual mutable loan in the mixed typing of
$#lkill($Gamma$, $alpha_0$)$, protected in $Gamma$, see the paragraph _Polarity_), and a future-type snapshot against the previous one. These
comparisons are read at the polarity $circle.small$, except two kinds. The comparisons whose
right-hand side is a future type (the steps of the subtype sequences of the loans, a future type
$tau_f$ against $tau_(f,0)$, the payload of a virtual mutable loan against its future type, and,
in the links of @sec-llbca-environments, the promise of a mutable borrow, the future type of a
reserved borrow and the content of a cyclic mutable borrow against the future type of its loan) are
the _links_ between a value given back and a future type, read at the polarity $plus.minus$:
each function-pointer comparison outside function-pointer types in them is read either as in a
pin or as a negative leaf (#box[SubtypeMixed-FnPtr-Link]). The comparisons which are the
first step of a give-back are links too, read at $plus.minus$ as well, so that a value given
back is linked to the future type of its loan by a sequence of links: the content of a reserved
loan whose reservation has ended ($not #kw("res")$) against its promise and, in the links of
@sec-llbca-environments, the promise of a reserved loan against the promise of its reserved
borrow and the content of a cyclic reserved loan against the promise of its cyclic reserved
borrow (likewise, the give-back payloads of $#box[#raw("endable_dying")]$, @sec-llbca-reorganizations).
The give-back payloads of a borrow which BC sees are BC facts; those of a borrow inside a content
which BC does not see are obtained from the BC facts on the type which stands for that content,
through the typing of the content against that type. These typings are therefore read at
$plus.minus$ as well: the retained content of a cyclic mutable borrow against its current type,
the borrow of an activated reserved borrow and the loan of an activated reserved loan against
the types they stand for, and the fields of a folded ADT against their declared types (as is
the supertype of an endable source, @sec-llbca-reorganizations).
The views $tau_"fn"$ and
$tau_("fn",0)$ of a function pointer are each checked against the signature of the function by
a pin, read at the polarity $plus.minus$ (RC-19, see the definition of pins). The shared views, the pinned views, the payload of a type
variable, the other promise checks and the other comparisons stay at $circle.small$. Inside a
function-pointer type, a type frozen before the entry of a pointer call may only be below the
view produced by the entry once the ghost of the call has ended, whereas outside
function-pointer types the ghost is an ordinary live lifetime, with which other facts read in
$Gamma$ are composed (the principle is explained with the mixed judgements). The forgettability
of #llbca values (of a payload and of an anonymous value, which the assignment, free and call
rules check) is a member of the mixed judgements too: its lifetime premises in $Gamma$, its
give-back comparisons and its premises on BC types in $tack.r_"ghost"$. The pointer-call
entry coerces the arguments and the entry environment in the mixed judgements; in the simulation
proof, its coercion is chosen to rewrite the stored type and the payload together, and the
comparisons it moves must hold in the mixed judgements (see the pointer-call paragraph,
@sec-llbca-statements). The lifetime conjuncts (orderings, deadness, liveness, validity, frozenness,
freshness, the filters $#plftfilter($Gamma$, $alpha$, $Alpha$)$, the coverage of hidden shared
loans and of the sets $Alpha_c$) and the operational checks (callability, the clauses of
function pointers checked at their type arguments, including BC's forgettability of a type
argument, and BC's forgettability of a concretization) are read in $Gamma$. The conjuncts which involve no lifetime context
(compatibility $~$, BC well-formedness $#pwellformed($cal(D)$, $#tobc($Delta$)$, $tau$)$ of the
stored types, move clauses, symbolic identifiers, agreement of the loan identifiers and of the
initial lifetimes of a pair) need no such choice.

*Definition (well-formed value):*
$#plocalwf($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v$, $#kw("allowDead")$)$ states that the value
$v$, located where the enclosing shared loans are $Alpha$, is well formed. $Alpha$ is reset to
$emptyset$ at the top of a binding and in the content of a cyclic value (which is checked under
its stored set $Alpha_c$), filtered under a borrow (as in #box[Subtype-MutableBorrow]) and grown
under a visible shared loan. The boolean $#kw("allowDead")$ admits the dead lifetimes which the
intermediate states of #box[Reorg-EndLifetimes] still contain (in the coverage of hidden shared
loans and of the sets $Alpha_c$, and in the conditions on the type arguments of function
pointers, which are then read after ending the dead lifetimes); the invariant is the case
$#kw("allowDead") = #llfalse$. The payload of a type variable and the content of a cyclic value
are checked with $#kw("allowDead") = #lltrue$. Every BC type stored in a value is well formed
in BC ($#pwellformed($cal(D)$, $#tobc($Delta$)$, $tau$)$, which only admits free lifetimes
outside function-pointer binders). The fields of a tuple and of an ADT are checked by the list
predicate $#plocalwfs($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#ov($v$)$, $#kw("allowDead")$)$
(defined after $#box[#raw("wf_value")]$). In the clause of a function pointer, $#ov($tau_j$)'$ is the list of
the type arguments in which the dead lifetimes are ended (outside the layout annotations) when
$#kw("allowDead")$ holds, and the
callability of the signature (in the pins) is checked at the lifetime arguments ended likewise (as computed
by #box[EndValue-FnPtr]): the validity, callability and collapse conditions on the type
arguments read $#ov($tau_j$)'$, the other conditions $#ov($tau_j$)$; $#pendc($Gamma$, $kappa^?$)$ is $emptyset$ if $kappa^?$ is dead and
$kappa^?$ otherwise (BC reference, _end on lifetimes and constraints_), and $Gamma'_gamma$ adds
$gamma$ to $Gamma'$ below every live lifetime of $Gamma'$. The predicates
$#ppin($cal(D)$, $Delta$, $Gamma$, $f$, $#ov($tau_j$)$, $tau$, $#kw("allowDead")$)$,
$#pcallableat($#kw("lft_valid")$, $cal(D)$, $Delta$, $Gamma$, $tau$)$ and
$#pvaluefrozen($Gamma$, $v$)$ are defined after $#box[#raw("wf_value")]$.

#[
  #show math.equation: set block(breakable: true)
  #let AD = $#kw("allowDead")$
  #let Wf(a, v, d) = $#plocalwf($cal(D)$, $Delta$, $Gamma$, a, v, d)$
  #let Wfs(a, vs, d) = $#plocalwfs($cal(D)$, $Delta$, $Gamma$, a, vs, d)$
  #let Bw(t) = $#pwellformed($cal(D)$, $#tobc($Delta$)$, t)$
  #let Le(a, b) = $#jlftle($Gamma$, a, b)$
  #let Dead(a) = $Gamma tack.r #ldead(a)$
  #let Sub(a, b) = $#jsubmixed($cal(D)$, $Delta$, $Gamma$, $emptyset$, a, b)$
  #let SubL(a, b) = $#jsubmixed($cal(D)$, $Delta$, $Gamma$, $emptyset$, a, b, p: $plus.minus Gamma$)$
  #let SSub(a, b) = $#jssubmixed($cal(D)$, $Delta$, $Gamma$, a, b)$
  #let SSubCore(a, b) = $#jssubcore($cal(D)$, $Delta$, $Gamma$, a, b)$
  #let SSubL(a, b) = $#jssubmixed($cal(D)$, $Delta$, $Gamma$, a, b, p: $plus.minus Gamma$)$
  #let Seq(a, t, ts) = $#psubtype_sequence($cal(D)$, $Delta$, $Gamma$, a, t, ts)$
  #let Ht(g, a, v, t) = $#phas_type_mixed($cal(D)$, $Delta$, g, a, v, t)$
  #let HtL(g, a, v, t) = $#phas_type_mixed($cal(D)$, $Delta$, g, a, v, t, p: $plus.minus Gamma$)$
  #let Fg(a, i, v) = $#jforgetv($cal(D)$, $Delta$, $Gamma$, a, i, v)$
  #let FgL(a, i, v) = $#jforgetv($cal(D)$, $Delta$, $Gamma$, a, i, v, p: $plus.minus Gamma$)$
  #let Cp(a, b) = $#jcompat($cal(D)$, a, b)$
  #let Len(x) = $#x.#kw("length")$
  #let Snap = $forall tau in tau_s. thin #Bw($tau$)$
  #let Cl(g, t) = $#pcallableat($#kw("lft_valid")$, $cal(D)$, $#tobc($Delta$)$, g, t)$
$
  & #Wf($Alpha$, $#avlit($(s, #kw("vis"))^?$, $v_"lit"$)$, AD) ::= top \
  & #Wf($Alpha$, $#avvar($a$, $v$)$, AD) \
  & quad ::= exists tau. thin Delta[a] = tau
    and #Wf($Alpha$, $v$, $#lltrue$) \
  & quad quad and #Ht($Gamma$, $Alpha$, $v$, $tau$)
    and #pvaluefrozen($Gamma$, $v$)
    and #Bw($tau$) \
  & quad quad and (#jtyforget($Delta$, $a$) arrow.r.double #Fg($emptyset$, $#llfalse$, $v$)) \
  & #Wf($Alpha$, $(#ov($v$))$, AD) ::= #Wfs($Alpha$, $#ov($v$)$, AD) \
  & #Wf($Alpha$, $#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$, AD) \
  & quad ::= #Le($alpha_0$, $alpha$)
    and (not #kw("vis") arrow.r.double #Dead($alpha$)) \
  & quad quad and #Seq($Alpha$, $tau_f$, $tau_s$) \
  & quad quad and #Bw($tau_f$)
    and #Snap \
  & #Wf($Alpha$, $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v$)$, AD) \
  & quad ::= #Le($alpha^?$, $alpha_0$)
    and #Cp($v$, $tau_p$) \
  & quad quad and #Sub($tau_p$, $tau_(p,0)$) \
  & quad quad and #Wf($#plftfilter($Gamma$, $alpha_0$, $Alpha$)$, $v$, AD) \
  & quad quad and #Bw($tau_p$) \
  & #Wf($Alpha$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$)$, AD) \
  & quad ::= #jcompat($cal(D)$, $tau_p$, $tau_c$)
    and #Dead($alpha^?$)
    and #Bw($tau_p$) \
  & quad quad and #Bw($tau_c$) \
  & quad quad and #Sub($tau_p$, $tau_(p,0)$) \
  & quad quad and #SSubCore($tau_(c,0)$, $tau_c$) \
  & quad quad and #Bw($tau_(c,0)$) \
  & #Wf($Alpha$, $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$, AD) \
  & quad ::= (not #kw("vis") arrow.r.double #Dead($alpha^?$)) \
  & quad quad and (forall gamma. thin gamma in Alpha_c arrow.r.double (AD and #Dead($gamma$))
    or exists gamma'^? in Alpha. thin #Le($gamma$, $gamma'^?$) and not (#Dead($gamma'^?$))) \
  & quad quad and #Seq($Alpha$, $tau_f$, $tau_s$) \
  & quad quad and #Bw($tau_f$)
    and #Snap \
  & #Wf($Alpha$, $#avcmb($ell$, $Alpha_c$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v$)$, AD) \
  & quad ::= #jcompat($cal(D)$, $tau_p$, $tau_c$)
    and #Dead($beta^?$)
    and #HtL($Gamma$, $emptyset$, $v$, $tau_c$) \
  & quad quad and #Wf($Alpha_c$, $v$, $#lltrue$) \
  & quad quad and #Bw($tau_p$)
    and #Bw($tau_c$) \
  & quad quad and #Sub($tau_p$, $tau_(p,0)$) \
  & quad quad and #SSubCore($tau_(c,0)$, $tau_c$) \
  & quad quad and #Bw($tau_(c,0)$) \
  & #Wf($Alpha$, $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$, AD) \
  & quad ::= #Wf($Alpha$, $v$, AD)
    and #Le($alpha_0$, $alpha$) \
  & quad quad and #HtL($#lkill($Gamma$, $alpha_0$)$, $Alpha$, $v$, $tau_f$) \
  & quad quad and #Seq($Alpha$, $tau_f$, $tau_s$) \
  & quad quad and #FgL($emptyset$, $#lltrue$, $v$) \
  & quad quad and #Bw($tau_f$)
    and #Snap \
  & #Wf($Alpha$, $#avfml($alpha^?$, $v$)$, AD) ::= #Wf($Alpha$, $v$, AD) \
  & #Wf($Alpha$, $#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$)$, AD) \
  & quad ::= (not #kw("vis") arrow.r.double (AD and #Dead($alpha^?$))
    or exists gamma^? in Alpha. thin #Le($alpha^?$, $gamma^?$) and not (#Dead($gamma^?$))) \
  & quad quad and #Wf($(#kw("if") #kw("vis") #kw("then") Alpha union {alpha^?} #kw("else") Alpha)$, $v$, AD) \
  & #Wf($Alpha$, $#avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$, AD) \
  & quad ::= #Le($alpha^?$, $alpha_0$)
    and #SSubL($tau_0$, $tau$) \
  & quad quad and #Bw($tau_0$)
    and #Bw($tau$) \
  & #Wf($Alpha$, $#avdsb($alpha^?$, $tau_0$, $tau$)$, AD) \
  & quad ::= #Dead($alpha^?$)
    and #Bw($tau$) \
  & quad quad and #SSubL($tau_0$, $tau$)
    and #Bw($tau_0$) \
  & #Wf($Alpha$, $#avrb($#kw("res")$, $ell$, $alpha_0$, $alpha$, $tau_p$, $tau_s$,
        $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$)$, AD) \
  & quad ::= #Le($alpha_0$, $alpha$)
    and #Le($beta^?$, $beta_0$)
    and #Le($alpha_0$, $beta_0$)
    and (not #kw("res") arrow.r.double #Dead($alpha$)) \
  & quad quad and #Seq($#plftfilter($Gamma$, $beta_0$, $Alpha$)$, $tau_p$, $tau_s$) \
  & quad quad and #jcompat($cal(D)$, $#platest($tau_p$, $tau_s$)$, $tau_f$) \
  & quad quad and #SubL($tau_f$, $tau_(f,0)$) \
  & quad quad and #Bw($tau_p$)
    and #Bw($tau_f$) \
  & quad quad and #Snap \
  & #Wf($Alpha$, $#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)$, AD) \
  & quad ::= #Bw($#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$)
    and #Wf($Alpha$, $v_b$, AD) \
  & quad quad and #HtL($Gamma$, $Alpha$, $v_b$, $#tmutb($beta^?$, $tau_f$, $tau_p$)$) \
  & #Wf($Alpha$, $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$)$, AD) \
  & quad ::= #Le($beta^?$, $beta_0$) \
  & quad quad and (forall gamma. thin gamma in Alpha_c arrow.r.double (AD and #Dead($gamma$)) \
  & quad quad quad or exists gamma'^? in #plftfilter($Gamma$, $beta_0$, $Alpha$). thin
      #Le($gamma$, $gamma'^?$) and not (#Dead($gamma'^?$))) \
  & quad quad and #jcompat($cal(D)$, $tau_f$, $#platest($tau_p$, $tau_s$)$) \
  & quad quad and #SubL($tau_f$, $tau_(f,0)$) \
  & quad quad and #Seq($#plftfilter($Gamma$, $beta_0$, $Alpha$)$, $tau_p$, $tau_s$) \
  & quad quad and #Bw($tau_f$)
    and #Bw($tau_p$) \
  & quad quad and #Snap \
  & #Wf($Alpha$, $#avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
        $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$, AD) \
  & quad ::= #Le($alpha^?$, $alpha_0$)
    and #Le($beta_0$, $beta^?$)
    and #Le($alpha_0$, $beta_0$) \
  & quad quad and #Wf($#plftfilter($Gamma$, $alpha_0$, $Alpha$)$, $v_c$, AD) \
  & quad quad and #Cp($v_c$, $tau_p$)
    and #jcompat($cal(D)$, $tau_p$, $tau_f$) \
  & quad quad and #Seq($Alpha$, $tau_f$, $tau_s$) \
  & quad quad and (not #kw("res") arrow.r.double #Dead($alpha^?$)
    and #HtL($Gamma$, $emptyset$, $v_c$, $tau_p$) \
  & quad quad quad and #FgL($emptyset$, $#lltrue$, $v_c$)) \
  & quad quad and (not #kw("vis") arrow.r.double #Dead($beta^?$)) \
  & quad quad and #Bw($tau_p$)
    and #Bw($tau_f$) \
  & quad quad and #Snap \
  & #Wf($Alpha$, $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$)$, AD) \
  & quad ::= #Dead($alpha^?$)
    and #Bw($#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$) \
  & quad quad and #Wf($Alpha$, $v_l$, AD) \
  & quad quad and #HtL($Gamma$, $Alpha$, $v_l$, $#tmutl($beta^?$, $tau_f$)$) \
  & #Wf($Alpha$, $#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$, AD) \
  & quad ::= #Le($beta_0$, $beta$)
    and (not #kw("vis") arrow.r.double #Dead($beta$)) \
  & quad quad and #Seq($Alpha$, $tau_f$, $tau_s$) \
  & quad quad and #Wf($Alpha_c$, $v_c$, $#lltrue$) \
  & quad quad and #FgL($emptyset$, $#lltrue$, $v_c$) \
  & quad quad and #Bw($tau_f$)
    and #Snap \
  & #Wf($Alpha$, $#avbox($v$)$, AD) ::= #Wf($Alpha$, $v$, AD) \
  & #Wf($Alpha$, $#avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon_k$)$)$, AD) \
  & quad ::= (exists T_d. thin #dlookup($cal(D)$, $Tau$) = T_d
    and (#kw("cons") arrow.l.r.double #ov($alpha^?$)^? = #pnone) \
  & quad quad quad and (forall #ov($alpha'^?$). thin #ov($alpha^?$)^? = #psome($#ov($alpha'^?$)$)
      arrow.r.double #Len($#ov($alpha'^?$)$) = #Len($#dfield($T_d$, "lifetimes")$)) \
  & quad quad quad and #Len($#ov($tau$)$) = #Len($#dfield($T_d$, "typeVars")$)
    and n < #Len($#dfield($T_d$, "constructors")$) \
  & quad quad quad and #kw("let") #ov($alpha''^?$) = #ogetd($#ov($alpha^?$)^?$,
      $[emptyset]^(#Len($#dfield($T_d$, "lifetimes")$))$) #kw("in") \
  & quad quad quad quad forall #ov($tau'_k$). thin
      #dfieldtypes($T_d$, $n$, $#ov($alpha''^?$)$, $#ov($tau$)$) = #ov($tau'_k$) arrow.r.double
      #Len($#ov($upsilon_k$)$) = #Len($#ov($tau'_k$)$) \
  & quad quad quad quad quad and (forall k. thin #Cp($upsilon_k$, $tau'_k$))
    and (not #kw("cons") arrow.r.double forall k. thin #HtL($Gamma$, $Alpha$, $upsilon_k$, $tau'_k$))) \
  & quad quad and #Wfs($Alpha$, $#ov($upsilon_k$)$, AD)
    and forall tau in #ov($tau$). thin #Bw($tau$) \
  & #Wf($Alpha$, $#avbot($#pnone$, $tau$)$, AD) ::= #Bw($tau$) \
  & #Wf($Alpha$, $#avbot($#psome($v$)$, $tau$)$, AD) \
  & quad ::= #FgL($Alpha$, $#llfalse$, $v$)
    and #Cp($v$, $tau$) \
  & quad quad and #Wf($Alpha$, $v$, AD)
    and #Bw($tau$) \
  & #Wf($Alpha$, $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$, AD) \
  & quad ::= #Wf($Alpha$, $v$, AD)
    and #Bw($tau$) \
  & quad quad and #Cp($v$, $tau$) \
  & quad quad and #SSub($tau_(i,0)$, $tau$)
    and #Bw($tau_(i,0)$) \
  & #Wf($Alpha$, $#avfnptr($f$, $#ov($tau_j$)$, $tau_"fn"$, $tau_("fn",0)$)$, AD) \
  & quad ::= #kw("let") #ov($tau_j$)' = #kw("if") AD #kw("then")
      #tsubst(${beta |-> emptyset | Gamma tack.r #ldead($beta$)}$, $#ov($tau_j$)$)
      #kw("else") #ov($tau_j$) #kw("in") \
  & quad quad exists f_d. thin #dlookup($cal(D)$, $f$) = f_d
    and #Len($#ov($tau_j$)$) = #Len($#dfield($f_d$, "typeVars")$) \
  & quad quad and exists n, C_0, #ov($tau'_k$), tau'. thin
    tau_("fn",0) = #tfnptr($n$, $C_0$, $#ov($tau'_k$)$, $tau'$) \
  & quad quad quad and #ppin($cal(D)$, $Delta$, $Gamma$, $f$, $#ov($tau_j$)$, $tau_("fn",0)$, AD)
    and #ppin($cal(D)$, $Delta$, $Gamma$, $f$, $#ov($tau_j$)$, $tau_"fn"$, AD) \
  & quad quad quad and #Bw($tau_"fn"$)
    and (forall tau_j in #ov($tau_j$). thin #Bw($tau_j$)) \
  & quad quad quad and (forall tau_j in #ov($tau_j$). thin #symbof($tau_j$) = emptyset)
    and (forall tau_j in #ov($tau_j$)'. thin #jallvalid($Gamma$, $tau_j$)) \
  & quad quad quad and (forall j, tau_j. thin #ov($tau_j$)\[j\] = tau_j arrow.r.double
      #dat($f_d$, "move", $j$) arrow.r.double #pmoveable($cal(D)$, $#tobc($Delta$)$, $tau_j$)) \
  & quad quad quad and (forall j, tau_j. thin #ov($tau_j$)\[j\] = tau_j arrow.r.double
      #dat($f_d$, "forget", $j$) arrow.r.double exists #ov($beta'$). \
  & quad quad quad quad
      #pfreshv($n$, $#ov($beta'$)$, $#plfts($Gamma$) union #plfts($tau_("fn",0)$) union #plfts($#ov($tau_j$)$)$) \
  & quad quad quad quad and #jforgetbc($cal(D)$, $#tobc($Delta$)$,
        $#lextend($Gamma$, $#ov($beta'$)$, $#topen($#ov($beta'$)$, $C_0$)$)$, $emptyset$, $#llfalse$, $tau_j$)) \
  & quad quad quad and (forall tau_j in #ov($tau_j$)'. thin #Cl($Gamma$, $tau_j$)) \
  & quad quad quad and (forall gamma. thin #pfresh($Gamma$, $gamma$) arrow.r.double
      forall j, tau_j. thin #ov($tau_j$)'[j] = tau_j arrow.r.double exists #ov($beta'$). \
  & quad quad quad quad #kw("let") Gamma' = #lextend($Gamma$, $#ov($beta'$)$, $#topen($#ov($beta'$)$, $C_0$)$)
      #kw("and") tau'_j = #pcollapse($Gamma'$, $gamma$, $tau_j$) #kw("in") \
  & quad quad quad quad quad
      #pfreshv($n$, $#ov($beta'$)$, $#plfts($Gamma$) union {gamma} union #plfts($tau_("fn",0)$) union #plfts($tau'_j$)$) \
  & quad quad quad quad quad and #Bw($tau'_j$) \
  & quad quad quad quad quad and (#dat($f_d$, "move", $j$) arrow.r.double
      #pmoveable($cal(D)$, $#tobc($Delta$)$, $tau'_j$)) \
  & quad quad quad quad quad and (#dat($f_d$, "forget", $j$) arrow.r.double
      #jforgetbc($cal(D)$, $#tobc($Delta$)$, $Gamma'_gamma$, $emptyset$, $#llfalse$, $tau'_j$))) \
  & quad quad quad and #Bw($tau_("fn",0)$) \
  & quad quad quad and exists n', C', #ov($tau''_k$), tau''. thin
      tau_"fn" = #tfnptr($n'$, $C'$, $#ov($tau''_k$)$, $tau''$)
$
]

The list predicate checks every element:
$
  #plocalwfs($cal(D)$, $Delta$, $Gamma$, $Alpha$, $[]$, $#kw("allowDead")$) &::= top \
  #plocalwfs($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v :: #ov($v$)$, $#kw("allowDead")$)
    &::= #plocalwf($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v$, $#kw("allowDead")$)
      and #plocalwfs($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#ov($v$)$, $#kw("allowDead")$)
$

*Definition (pin of a function pointer):* a function pointer to $f$ at the type arguments
$#ov($tau_j$)$ is _pinned_ at $tau$ when some re-instantiation of the signature of $f$ is a
polarized shared subtype of $tau$, at the polarity $plus.minus$ (paragraph _Mixed judgements_ of @sec-llbca-statements). A re-instantiation
consists of fresh names $#ov($beta$)$ for the binders of $tau$ (so that $#ov($kappa^?$)$ may name
a bound variable of the view), one optional lifetime $kappa^?_i$ per lifetime parameter of $f$
(free, $emptyset$, or some $beta$), and type arguments $#ov($tau'_j$)$ which re-instantiate
the dead lifetimes of $#ov($tau_j$)$ ($#preinst($Gamma_b$, $tau_j$, $tau'_j$)$, below). The pin
is read in $Gamma$ and protected in the protection context $Gamma_b$ (polarity $plus.minus Gamma_b$), which
also fixes the dead lifetimes that may be re-instantiated and their targets; the names
$#ov($beta$)$ are fresh for $Gamma_b$ too, so that no binder is taken for an anchor (a lifetime
frozen in $Gamma_b$ may be dead, hence absent, in $Gamma$). We write
$#ppin($cal(D)$, $Delta$, $Gamma$, $f$, $#ov($tau_j$)$, $tau$, $#kw("allowDead")$)$ for
$#ppin($cal(D)$, $Delta$, $Gamma$, $f$, $#ov($tau_j$)$, $tau$, $#kw("allowDead")$, prot: $Gamma$)$.
Only the pins of the shared views read in a killed context (#box[SharedSubtype-MutableLoan-Right])
have $Gamma_b != Gamma$. The
re-instantiation is needed because the lifetime-ending substitutions and the collapse of
#box[Eval-CallPtr-Body-Return] rewrite the type arguments of a pin; it covers $emptyset$
because #box[EndValue-FnPtr] writes literal $emptyset$ into the stored type arguments, which the
collapse then replaces by a ghost. It is chosen per occurrence, not per lifetime: a dead lifetime
behaves as $emptyset$, and #box[EndValue-FnPtr] merges distinct dead lifetimes of the type
arguments into $emptyset$, whose occurrences must then be re-instantiated independently. As in
the clause FnPtr of $#box[#raw("wf_value")]$, $#ov($tau'_j$)'$ is $#ov($tau'_j$)$ in which the
dead lifetimes are ended (outside the layout annotations) when $#kw("allowDead")$ holds, and the
callability is checked at the lifetime arguments ended likewise. Finally (RC-21), the pin
carries the forget clause of the $gamma$-clause of the clause FnPtr at its own signature instance:
for every $gamma$ fresh for $Gamma$, every type argument $tau_j$ for which $f$ has the forget clause
is well formed and its collapse $tau^gamma_j$ in the extension $Gamma'$ of $Gamma$ by the
constraints $C_kappa$ of the re-instantiated signature (opened at $#ov($beta'$)$ fresh, also for
$tau_j$) is forgettable in $Gamma'_gamma$. A pointer call opens the instance of the pin of the
current view at the call lifetimes, which satisfy the constraints of $f$
(#box[Eval-CallPtr]), hence $#topen($#ov($alpha$)$, $C_kappa$)$, under which the clause gives the
forget clause of _Eval-Call_ for the collapsed type arguments; the instance is kept by the links
and transported by the other pin transports.
The pin is read at $plus.minus Gamma_b$ (RC-19), as the links: a link from a pinned view
then gives a pin of its target by #box[SharedSubtypeMixed-Trans], whereas a pin at $+Gamma_b$ is
not preserved by the links (_Remark (pins at $plus.minus Gamma_b$)_ below).

#[
  #show math.equation: set block(breakable: true)
  #let AD = $#kw("allowDead")$
  #let Len(x) = $#x.#kw("length")$
  #let Cl(g, t) = $#pcallableat($#kw("lft_valid")$, $cal(D)$, $#tobc($Delta$)$, g, t)$
$
  & #ppin($cal(D)$, $Delta$, $Gamma$, $f$, $#ov($tau_j$)$, $tau$, AD, prot: $Gamma_b$) ::=
    exists f_d, n, C, #ov($tau_k$), tau_o, #ov($beta$), #ov($kappa^?$), #ov($tau'_j$). thin
    #dlookup($cal(D)$, $f$) = f_d
    and tau = #tfnptr($n$, $C$, $#ov($tau_k$)$, $tau_o$) \
  & quad and #pfreshv($n$, $#ov($beta$)$, $#plfts($Gamma$) union #plfts($Gamma_b$) union #plfts($#ov($tau_j$)$)$)
    and #Len($#ov($kappa^?$)$) = #Len($#dfield($f_d$, "lifetimes")$) \
  & quad and #Len($#ov($tau'_j$)$) = #Len($#ov($tau_j$)$)
    and (forall j. thin #preinst($Gamma_b$, $tau_j$, $tau'_j$)) \
  & quad and #jssubmixed($cal(D)$, $Delta$, $Gamma$,
      $#tfnsig($cal(D)$, $f$, $#ov($beta$)$, $#ov($kappa^?$)$, $#ov($tau'_j$)$)$, $tau$, p: $plus.minus Gamma_b$) \
  & quad and #Cl($Gamma$, $#tfnsig($cal(D)$, $f$, $#ov($beta$)$,
      $(#kw("if") AD #kw("then") #pendc($Gamma$, $#ov($kappa^?$)$) #kw("else") #ov($kappa^?$))$,
      $#ov($tau'_j$)'$)$) \
  & quad and (forall gamma. thin #pfresh($Gamma$, $gamma$) arrow.r.double
      forall j, tau_j. thin #ov($tau_j$)\[j\] = tau_j arrow.r.double
      #dat($f_d$, "forget", $j$) arrow.r.double \
  & quad quad exists C_kappa, #ov($tau^s_k$), tau^s_o, #ov($beta'$). thin
      #tfnsig($cal(D)$, $f$, $#ov($beta$)$, $#ov($kappa^?$)$, $#ov($tau'_j$)$)
        = #tfnptr($n$, $C_kappa$, $#ov($tau^s_k$)$, $tau^s_o$) and \
  & quad quad quad #kw("let") Gamma' = #lextend($Gamma$, $#ov($beta'$)$, $#topen($#ov($beta'$)$, $C_kappa$)$)
      #kw("and") tau^gamma_j = #pcollapse($Gamma'$, $gamma$, $tau_j$) #kw("in") \
  & quad quad quad quad #pwellformed($cal(D)$, $#tobc($Delta$)$, $tau_j$)
      and #pfreshv($n$, $#ov($beta'$)$, $#plfts($Gamma$) union {gamma}
        union #plfts($#tfnsig($cal(D)$, $f$, $#ov($beta$)$, $#ov($kappa^?$)$, $#ov($tau'_j$)$)$)
        union #plfts($tau_j$)$) \
  & quad quad quad quad and #jforgetbc($cal(D)$, $#tobc($Delta$)$, $Gamma'_gamma$, $emptyset$, $#llfalse$, $tau^gamma_j$))
$
]

_Remark (pins at $plus.minus Gamma_b$)._ Let `f` return a pointer of type `for<c> fn(&c u32)`
(the binder $c$ belongs to the declared output of `f`, so no re-instantiation reaches it), let
$g$ be a ghost and $r$ a live lifetime unrelated to $g$. A link may retype `f` from its signature
to `fn() -> for<c where c <= g> fn(&r u32)` (a #box[SubtypeMixed-FnPtr-Neg-Kill] leaf, protected
vacuously): in $#lkill($Gamma$, $G$)$, $g$ is dead, so opening $c$ under $c <= g$ kills $c$ and the
parameter premise $c <= r$ holds. In $Gamma$ the opening keeps $c$ live and $c <= r$ fails, so the
target has no pin at $+Gamma_b$. A pin at $plus.minus Gamma_b$ may thus be a whole
#box[SharedSubtypeMixed-FnPtr-Link] leaf, read in $#lkill($Gamma$, $G$)$, including the top-level
structure of the parameters and of the output of the view. A call through the pointer does not
need more: every lifetime at a non-contravariant position of the view (an invariant position
under a mutable borrow of a parameter included) is safe, hence live in $#lkill($Gamma_b$, $G$)$,
and the comparisons between lifetimes live in $#lkill($Gamma$, $G$)$ hold in $Gamma$; a lifetime
argument of `f` compared, at contravariant positions only, with lifetimes dead in
$#lkill($Gamma$, $G$)$ may be instantiated below them. The output of the call is related to the
visible output only by a link, at $plus.minus Gamma$ (in the example above, the output
`for<c> fn(&c u32)` is not a BC subtype in $Gamma$ of `for<c where c <= g> fn(&r u32)`).

*Definition (re-instantiation of the dead lifetimes):* $#preinst($Gamma$, $tau$, $tau'$)$
states that the BC type $tau'$ is obtained from $tau$ by replacing, independently at each
occurrence, optional free lifetimes that are dead in $#lkill($Gamma$, $#lghosts($Gamma$)$)$ (in
particular $emptyset$) by $emptyset$ or by a ghost; two occurrences of the same lifetime may be
replaced differently. All the occurrences of optional free lifetimes count, including those of
$emptyset$, those in the layout annotations and those in the constraints of function-pointer
types; the bound lifetimes are left unchanged. Formally, $tau$ and $tau'$ have the same
structure (they coincide once their optional free lifetimes are erased), and any two
corresponding occurrences of optional free lifetimes, $x$ in $tau$ and $x'$ in $tau'$, satisfy
$
  x' = x or (not #jlftlive($#lkill($Gamma$, $#lghosts($Gamma$)$)$, $x$)
    and x' in {emptyset} union #lghosts($Gamma$))
$

*Definition (callability with optional liveness):* BC's callability is parameterized by the
predicate its liveness premises read: $#pcallableat($#kw("live")$, $cal(D)$, $Delta$, $Gamma$,
$tau$)$ is the definition of $#pcallable($cal(D)$, $Delta$, $Gamma$, $tau$)$ (_callable_, BC
reference) in which every premise $#jlftlive($Gamma$, $alpha^?$)$ reads
$#kw("live") (Gamma, alpha^?)$; $#pcallable($cal(D)$, $Delta$, $Gamma$, $tau$)$ is the instance
by the liveness $#jlftlive($Gamma$, $alpha^?$)$ (false at $emptyset$). The clause of a function
pointer and its pins use the instance by the validity $#plftvalid($Gamma$, $alpha^?$)$, which holds at
$emptyset$: the lifetimes that have ended since the creation of the pointer count as live.

*Definition (frozen values):* $#pvaluefrozen($Gamma$, $v$)$ states that every lifetime that the
BC view of $v$ inspects is nonempty and frozen in $Gamma$ (written $alpha^? in
Gamma.#kw("frozen")$, which fails at $emptyset$). It first needs the frozenness
$#jallfrozendeep($Gamma$, $tau$)$ of a BC type, which opens the binders of function-pointer
types with fresh lifetimes, frozen in the extended context $#laddfrozenv($Gamma$, $#ov($beta$)$)$
($Gamma$ in which $#ov($beta$)$ are added to the live and to the frozen lifetimes): they are
instantiated with frozen lifetimes when the pointer is called. Here $kappa^?$ ranges over optional
lifetimes, free or bound (BC reference, _Bound lifetimes and function-pointer binders_), and
$kappa^? in Gamma.#kw("frozen")$ reads $kappa^?$ as an optional free lifetime, a bound lifetime
being read as $emptyset$: it fails at $emptyset$ and at bound lifetimes. As
$#jallvalid($Gamma$, $tau$)$, the
predicate ignores the layout annotations (the type of $#tbot($tau$)$ and the type arguments of
unfolded constructors):
#[
  #show math.equation: set block(breakable: true)
  #let Fd(g, t) = $#jallfrozendeep(g, t)$
  #let Fr(l) = $#l in Gamma.#kw("frozen")$
$
  & #Fd($Gamma$, $tau_"lit"$) ::= top quad quad #Fd($Gamma$, $a$) ::= top \
  & #Fd($Gamma$, $(#ov($tau$))$) ::= forall tau in #ov($tau$). thin #Fd($Gamma$, $tau$) \
  & #Fd($Gamma$, $#tmutb($kappa^?$, $tau_p$, $tau_c$)$) \
  & quad ::= #Fr($kappa^?$) and #Fd($Gamma$, $tau_p$) and #Fd($Gamma$, $tau_c$) \
  & #Fd($Gamma$, $#tshrb($kappa^?$, $tau$)$) ::= #Fr($kappa^?$) and #Fd($Gamma$, $tau$) \
  & #Fd($Gamma$, $#tmutl($kappa^?$, $tau$)$) ::= #Fr($kappa^?$) and #Fd($Gamma$, $tau$) \
  & #Fd($Gamma$, $#tshrl($kappa^?$, $tau$)$) ::= #Fr($kappa^?$) and #Fd($Gamma$, $tau$) \
  & #Fd($Gamma$, $#tresb($kappa^?$, $tau_p$, $kappa'^?$, $tau_f$)$) \
  & quad ::= #Fr($kappa^?$) and #Fr($kappa'^?$) and #Fd($Gamma$, $tau_p$) \
  & quad quad and #Fd($Gamma$, $tau_f$) \
  & #Fd($Gamma$, $#tresl($kappa^?$, $tau_p$, $tau_c$, $kappa'^?$, $tau_f$)$) \
  & quad ::= #Fr($kappa^?$) and #Fr($kappa'^?$) and #Fd($Gamma$, $tau_p$) \
  & quad quad and #Fd($Gamma$, $tau_c$) and #Fd($Gamma$, $tau_f$) \
  & #Fd($Gamma$, $#tbox($tau$)$) ::= #Fd($Gamma$, $tau$) \
  & #Fd($Gamma$, $#tadt[$Tau$][$#ov($kappa^?$)$][$#ov($tau$)$]$) \
  & quad ::= (forall kappa^? in #ov($kappa^?$). thin #Fr($kappa^?$)) and forall tau in #ov($tau$). thin #Fd($Gamma$, $tau$) \
  & #Fd($Gamma$, $#tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon$)$)$) ::=
    forall upsilon in #ov($upsilon$). thin #Fd($Gamma$, $upsilon$) \
  & #Fd($Gamma$, $#tbot($tau$)$) ::= top \
  & #Fd($Gamma$, $#tfnptr($n$, $C$, $#ov($tau_k$)$, $tau$)$) ::= exists #ov($beta$). \
  & quad #pfreshv($n$, $#ov($beta$)$, $#plfts($Gamma$) union #plfts($#tfnptr($n$, $C$, $#ov($tau_k$)$, $tau$)$)$) \
  & quad and #pclosed($#topen($#ov($beta$)$, $C$)$) \
  & quad and (forall alpha in #plfts($#topen($#ov($beta$)$, $C$)$). thin
      alpha in (#laddfrozenv($Gamma$, $#ov($beta$)$)).#kw("frozen")) \
  & quad and (forall tau' in #ov($tau_k$). thin #Fd($#laddfrozenv($Gamma$, $#ov($beta$)$)$, $#topen($#ov($beta$)$, $tau'$)$)) \
  & quad and #Fd($#laddfrozenv($Gamma$, $#ov($beta$)$)$, $#topen($#ov($beta$)$, $tau$)$) \
  & #Fd($Gamma$, $#tsymb($s$, $tau_"lit"$)$) ::= top \
  & #Fd($Gamma$, $#tite($s$, $tau_0$, $tau_1$)$) ::= #Fd($Gamma$, $tau_0$) and #Fd($Gamma$, $tau_1$)
$
]
$#pvaluefrozen($Gamma$, $v$)$ then checks the lifetimes and the BC types stored in $v$. It ignores
the bottom type annotations, the lifetime and type arguments of an ADT seen as a constructor
application ($#kw("cons") = #lltrue$), the lifetime of a hidden shared loan (invisible to BC), the
sets $Alpha_c$ stored in CMB, CRB and CRL, and the concretization of a type variable (only its
payload is inspected); a cyclic mutable loan is never frozen. The fields of a tuple and of an ADT
are checked by the list predicate $#pvaluesfrozen($Gamma$, $#ov($v$)$)$:
#[
  #show math.equation: set block(breakable: true)
  #let Fv(v) = $#pvaluefrozen($Gamma$, v)$
  #let Fd(t) = $#jallfrozendeep($Gamma$, t)$
  #let Fr(l) = $#l in Gamma.#kw("frozen")$
  #let Snap = $forall tau in tau_s. thin #Fd($tau$)$
$
  & #Fv($#avlit($(s, #kw("vis"))^?$, $v_"lit"$)$) ::= top quad quad
    #Fv($#avvar($a$, $v$)$) ::= #Fv($v$) \
  & #Fv($(#ov($v$))$) ::= #pvaluesfrozen($Gamma$, $#ov($v$)$) \
  & #Fv($#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$) \
  & quad ::= #Fr($alpha_0$) and #Fr($alpha$) and #Fd($tau_f$) \
  & quad quad and #Snap \
  & #Fv($#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v$)$) \
  & quad ::= #Fr($alpha_0$) and #Fr($alpha^?$) and #Fd($tau_(p,0)$) and #Fd($tau_p$) \
  & quad quad and #Fv($v$) \
  & #Fv($#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$)$) \
  & quad ::= #Fr($alpha^?$) and #Fd($tau_(p,0)$) and #Fd($tau_p$) \
  & quad quad and #Fd($tau_(c,0)$) and #Fd($tau_c$) \
  & #Fv($#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$) ::= #kw("false") \
  & #Fv($#avcmb($ell$, $Alpha_c$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v$)$) \
  & quad ::= #Fr($beta^?$) and #Fd($tau_(p,0)$) and #Fd($tau_p$) \
  & quad quad and #Fd($tau_(c,0)$) and #Fd($tau_c$) and #Fv($v$) \
  & #Fv($#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$) \
  & quad ::= #Fr($alpha_0$) and #Fr($alpha$) and #Fv($v$) \
  & quad quad and #Fd($tau_f$) \
  & quad quad and #Snap \
  & #Fv($#avfml($alpha^?$, $v$)$) ::= #Fr($alpha^?$) and #Fv($v$) \
  & #Fv($#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$)$)
    ::= (not #kw("vis") or #Fr($alpha^?$)) and #Fv($v$) \
  & #Fv($#avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$) \
  & quad ::= #Fr($alpha_0$) and #Fd($tau_0$) and #Fr($alpha^?$) and #Fd($tau$) \
  & #Fv($#avdsb($alpha^?$, $tau_0$, $tau$)$) \
  & quad ::= #Fr($alpha^?$) and #Fd($tau_0$) and #Fd($tau$) \
  & #Fv($#avrb($#kw("res")$, $ell$, $alpha_0$, $alpha$, $tau_p$, $tau_s$,
        $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$)$) \
  & quad ::= #Fr($alpha_0$) and #Fr($alpha$) and #Fr($beta_0$) and #Fr($beta^?$) \
  & quad quad and #Fd($tau_p$) and #Fd($tau_(f,0)$) and #Fd($tau_f$) \
  & quad quad and #Snap \
  & #Fv($#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)$) \
  & quad ::= #Fr($alpha^?$) and #Fr($beta^?$) and #Fv($v_b$) \
  & quad quad and #Fd($tau_p$) and #Fd($tau_f$) \
  & #Fv($#avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$)$) \
  & quad ::= #Fr($beta_0$) and #Fr($beta^?$) and #Fd($tau_(f,0)$) \
  & quad quad and #Fd($tau_f$) and #Fd($tau_p$) and #Snap \
  & #Fv($#avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
        $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$) \
  & quad ::= #Fr($alpha_0$) and #Fr($alpha^?$) and #Fr($beta_0$) and #Fr($beta^?$) \
  & quad quad and #Fv($v_c$) and #Fd($tau_p$) and #Fd($tau_f$) \
  & quad quad and #Snap \
  & #Fv($#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$)$) \
  & quad ::= #Fr($alpha^?$) and #Fr($beta^?$) and #Fv($v_l$) \
  & quad quad and #Fd($tau_p$) and #Fd($tau_c$) and #Fd($tau_f$) \
  & #Fv($#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$) \
  & quad ::= #Fr($beta_0$) and #Fr($beta$) and #Fv($v_c$) \
  & quad quad and #Fd($tau_f$) \
  & quad quad and #Snap \
  & #Fv($#avbox($v$)$) ::= #Fv($v$) \
  & #Fv($#avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon$)$)$) \
  & quad ::= #pvaluesfrozen($Gamma$, $#ov($upsilon$)$) \
  & quad quad and (not #kw("cons") arrow.r.double exists #ov($alpha'^?$). thin
      #ov($alpha^?$)^? = #psome($#ov($alpha'^?$)$) \
  & quad quad quad and (forall alpha^? in #ov($alpha'^?$). thin #Fr($alpha^?$)) and forall tau in #ov($tau$). thin #Fd($tau$)) \
  & #Fv($#avbot($#pnone$, $tau$)$) ::= top quad quad
    #Fv($#avbot($#psome($v$)$, $tau$)$) ::= #Fv($v$) \
  & #Fv($#avfnptr($f$, $#ov($tau$)$, $tau_"fn"$, $tau_("fn",0)$)$) \
  & quad ::= (forall tau in #ov($tau$). thin #Fd($tau$)) and #Fd($tau_"fn"$) and #Fd($tau_("fn",0)$) \
  & #Fv($#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$) \
  & quad ::= #Fv($v$) and #Fd($tau_(i,0)$) and #Fd($tau$) \
  & #pvaluesfrozen($Gamma$, $[]$) ::= top quad quad
    #pvaluesfrozen($Gamma$, $v :: #ov($v$)$) ::= #Fv($v$) and #pvaluesfrozen($Gamma$, $#ov($v$)$)
$
]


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
We write $Omega.#kw("bindings")$ for the list of the $(b, v)$ pairs of the bindings of $Omega$,
the frame elements being removed:
$
  [].#kw("bindings") ::= [] quad quad
  (#ebinding($b$, $v$) :: Omega).#kw("bindings") ::= (b, v) :: Omega.#kw("bindings") quad quad
  (#eframe :: Omega).#kw("bindings") ::= Omega.#kw("bindings")
$

Anonymous bindings hold values overwritten by assignments that we preserve because
they may contain borrows or loans that we haven't ended yet (the assignment rule moves the
value it is about to overwrite into an anonymous binding (@sec-llbca-statements)). Their
forgettability is checked in the mixed judgements of $Gamma$ (see _Droppable anonymous values_
below).
The operand rules #box[Op-Tuple] and #box[Op-Cons] (@fig-operand-eval) also push the results
of the operands already evaluated as anonymous bindings while they evaluate the remaining
ones. These _held intermediates_ $#ov($v_h$)$ form a prefix of the environment, on top of the
_persistent_ environment $Omega$:
$
  #llbcConsAnonList($[]$, $Omega$) ::= Omega quad quad
  #llbcConsAnonList($v :: #ov($v_h$)$, $Omega$) ::= \_ |-> v :: #llbcConsAnonList($#ov($v_h$)$, $Omega$)
$
They are not overwritten values but parts of the tuple or constructor under construction:
they take part in the well-formedness of the environment and in the links between borrows and
loans, but they need not be droppable (see _Well-formedness with held intermediates_ below).

We push an #eframe whenever we enter a function body.
When relating an #llbca environment to a BC environment, the BC environment only
talks about the current frame (there is thus no notion of frame in BC).
What makes this work is that we require all the lifetimes used outside of the
current frame to be frozen, except the lifetimes of hidden shared loans and the
sets $Alpha_c$ stored in cyclic values: this
way we make sure that reorganization leaves the BC view of the frame untouched
(this is our "framing rule", the last conjunct of _Well-formedness with held intermediates_
below).

*Definition (well-formed environment):*
A loan identifier designates a loan, and the mutable (ordinary, reserved or cyclic) borrow
which owns it:
$
  #ploanid($v$) &::= #psome($ell$) quad "if" v in {#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$),
    #avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$),
    #avsl($#kw("vis")$, $ell$, $alpha^?$, $v'$), \
  & quad quad #avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
        $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$),
    #avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)} \
  #pmutborrowid($v$) &::= #psome($ell$) quad "if" v in {#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v$),
    #avcmb($ell$, $Alpha_c$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v$), \
  & quad quad #avrb($#kw("res")$, $ell$, $alpha_0$, $alpha$, $tau_p$, $tau_s$,
        $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$),
    #avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$)}
$
and both are $#pnone$ otherwise; shared borrows are excluded from $#pmutborrowid($v$)$, since
several shared borrows may designate the same shared loan. A mutable loan and its mutable
borrow agree on their initial lifetimes, and the promise of the borrow is below the base future
type of the loan:
$
  #prelatedmutb($cal(D)$, $Delta$, $Gamma$, $alpha_(l,0)$, $alpha_(b,0)$, $tau_f$, $tau_p$) ::=
    alpha_(l,0) = alpha_(b,0) and #jsubmixed($cal(D)$, $Delta$, $Gamma$, $emptyset$, $tau_p$, $tau_f$, p: $plus.minus Gamma$)
$
The declaration context is well formed when its type and function declarations are:
$
  #pdeclswf($cal(D)$) ::= (forall Tau, T_d. thin #dlookup($cal(D)$, $Tau$) = T_d arrow.r.double
      #pwfdecl($cal(D)$, $T_d$))
    and (forall f, f_d. thin #dlookup($cal(D)$, $f$) = f_d arrow.r.double #pwffundecl($cal(D)$, $f_d$))
$
The well-formedness of an environment requires every binding to be well formed, every borrow
to be linked to its loan and conversely, the uniqueness of the loan and mutable borrow
identifiers, and the agreement of the symbolic identifiers. Paths are read in the whole
environment ($#jread($Omega$, $pi$, $v$)$, @sec-llbca-path-access); the metavariables on the
left of the outermost $arrow.r.double$ are universally quantified. In the links, the subscripts
$l$ and $b$ designate the fields of the loan and of the borrow. A link does not require the
loan and the borrow to be disjoint: because ADT declarations may be recursive, the borrow graph
need not be acyclic, and a loan may lie inside its own borrow. Hiding a loan only removes it
from the BC view, so the links hold for visible and hidden loans alike.

#[
  #show math.equation: set block(breakable: true)
  #let AD = $#kw("allowDead")$
  #let Sub(a, b) = $#jsubmixed($cal(D)$, $Delta$, $Gamma$, $emptyset$, a, b)$
  #let SubL(a, b) = $#jsubmixed($cal(D)$, $Delta$, $Gamma$, $emptyset$, a, b, p: $plus.minus Gamma$)$
  #let Ht(a, b) = $#phas_type_mixed($cal(D)$, $Delta$, $Gamma$, $emptyset$, a, b)$
  #let HtL(a, b) = $#phas_type_mixed($cal(D)$, $Delta$, $Gamma$, $emptyset$, a, b, p: $plus.minus Gamma$)$
  #let RL(r, al, tp, vc, v, bl, tf, ts) = $#avrl(r, $ell$, $alpha_0$, al, tp, vc, v, $beta_0$, bl, tf, ts)$
  #let RB(r, a, tp, ts, b, tf0, tf) = $#avrb(r, $ell$, $alpha_0$, a, tp, ts, $beta_0$, b, tf0, tf)$
  #let Rel = $#prelatedmutb($cal(D)$, $Delta$, $Gamma$, $alpha_(l,0)$, $alpha_(b,0)$, $tau_f$, $tau_p$)$
$
  & #penvwf($cal(D)$, $Delta$, $Gamma$, $Omega$, AD) ::= \
  & quad #pdeclswf($cal(D)$) \
  & quad and #ptyvarwf($cal(D)$, $Delta$, $Gamma$) \
  & quad and (forall p in Omega.#kw("bindings"). thin
      #plocalwf($cal(D)$, $Delta$, $Gamma$, $emptyset$, $p.2$, AD)) \
  & quad and (#jread($Omega$, $pi_l$, $#avml($#kw("vis")$, $ell$, $alpha_(l,0)$, $alpha_l$, $tau_f$, $tau_s$)$)
    arrow.r.double exists pi_b, alpha_(b,0), alpha_b^?, tau_(p,0), tau_p, v_"cur". \
  & quad quad #jread($Omega$, $pi_b$, $#avmb($ell$, $alpha_(b,0)$, $alpha_b^?$, $tau_(p,0)$, $tau_p$, $v_"cur"$)$)
    and #Rel) \
  & quad and (#jread($Omega$, $pi_b$, $#avmb($ell$, $alpha_(b,0)$, $alpha_b^?$, $tau_(p,0)$, $tau_p$, $v_"cur"$)$)
    arrow.r.double exists pi_l, #kw("vis"), alpha_(l,0), alpha_l, tau_f, tau_s. \
  & quad quad #jread($Omega$, $pi_l$, $#avml($#kw("vis")$, $ell$, $alpha_(l,0)$, $alpha_l$, $tau_f$, $tau_s$)$)
    and #Rel) \
  & quad and (#jread($Omega$, $pi_l$, $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$)
    arrow.r.double exists pi_b, beta^?, tau_(p,0), tau_p, tau_(c,0), tau_c, v_c. \
  & quad quad #jread($Omega$, $pi_b$, $#avcmb($ell$, $Alpha_c$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$)
    and #HtL($v_c$, $tau_f$)) \
  & quad and (#jread($Omega$, $pi_b$, $#avcmb($ell$, $Alpha_c$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$)
    arrow.r.double exists pi_l, #kw("vis"), alpha^?, tau_f, tau_s. \
  & quad quad #jread($Omega$, $pi_l$, $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$)
    and #HtL($v_c$, $tau_f$)) \
  & quad and (#jread($Omega$, $pi_l$,
      RL($#kw("res")$, $alpha_l^?$, $tau_(p,l)$, $v_c$, $#kw("vis")$, $beta_l^?$, $tau_(f,l)$, $tau_(s,l)$)) \
  & quad quad arrow.r.double exists pi_b, #kw("res")_b, alpha_b, beta_b^?, tau_(p,b), tau_(f,b,0), tau_(f,b), tau_(s,b). \
  & quad quad quad #jread($Omega$, $pi_b$,
      RB($#kw("res")_b$, $alpha_b$, $tau_(p,b)$, $tau_(s,b)$, $beta_b^?$, $tau_(f,b,0)$, $tau_(f,b)$)) \
  & quad quad quad and #SubL($tau_(p,l)$, $tau_(p,b)$)
    and #SubL($tau_(f,b)$, $tau_(f,l)$)) \
  & quad and (#jread($Omega$, $pi_b$,
      RB($#kw("res")_b$, $alpha_b$, $tau_(p,b)$, $tau_(s,b)$, $beta_b^?$, $tau_(f,b,0)$, $tau_(f,b)$)) \
  & quad quad arrow.r.double exists pi_l, #kw("res"), #kw("vis"), alpha_l^?, beta_l^?, tau_(p,l), tau_(f,l), tau_(s,l), v_c. \
  & quad quad quad #jread($Omega$, $pi_l$,
      RL($#kw("res")$, $alpha_l^?$, $tau_(p,l)$, $v_c$, $#kw("vis")$, $beta_l^?$, $tau_(f,l)$, $tau_(s,l)$)) \
  & quad quad quad and #SubL($tau_(p,l)$, $tau_(p,b)$)
    and #SubL($tau_(f,b)$, $tau_(f,l)$)) \
  & quad and (#jread($Omega$, $pi_l$,
      $#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta_l$, $tau_(f,l)$, $tau_(s,l)$, $v_c$)$) \
  & quad quad arrow.r.double exists pi_b, beta_b^?, tau_(f,b,0), tau_(f,b), tau_p, tau_(s,b). \
  & quad quad quad #jread($Omega$, $pi_b$,
      $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta_b^?$, $tau_(f,b,0)$, $tau_(f,b)$, $tau_p$, $tau_(s,b)$)$) \
  & quad quad quad and #HtL($v_c$, $tau_p$)
    and #SubL($tau_(f,b)$, $tau_(f,l)$)) \
  & quad and (#jread($Omega$, $pi_b$,
      $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta_b^?$, $tau_(f,b,0)$, $tau_(f,b)$, $tau_p$, $tau_(s,b)$)$) \
  & quad quad arrow.r.double exists pi_l, #kw("vis"), beta_l, tau_(f,l), tau_(s,l), v_c. \
  & quad quad quad #jread($Omega$, $pi_l$,
      $#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta_l$, $tau_(f,l)$, $tau_(s,l)$, $v_c$)$) \
  & quad quad quad and #HtL($v_c$, $tau_p$)
    and #SubL($tau_(f,b)$, $tau_(f,l)$)) \
  & quad and (#jread($Omega$, $pi$, $v$) arrow.r.double thick #jread($Omega$, $pi'$, $v'$) arrow.r.double
      #ploanid($v$) = #psome($ell$) arrow.r.double #ploanid($v'$) = #psome($ell$) arrow.r.double pi' = pi) \
  & quad and (#jread($Omega$, $pi$, $v$) arrow.r.double thick #jread($Omega$, $pi'$, $v'$) arrow.r.double
      #pmutborrowid($v$) = #psome($ell$) arrow.r.double #pmutborrowid($v'$) = #psome($ell$) arrow.r.double pi' = pi) \
  & quad and (#jread($Omega$, $pi_b$, $#avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$)
    arrow.r.double exists pi_l, #kw("vis"), beta^?, v_l. \
  & quad quad #jread($Omega$, $pi_l$, $#avsl($#kw("vis")$, $ell$, $beta^?$, $v_l$)$)
    and #jlftle($Gamma$, $alpha_0$, $beta^?$)
    and #jshared_type($cal(D)$, $Delta$, $Gamma$, $v_l$, $tau_0$)) \
  & quad and (#jread($Omega$, $pi$, $#avlit($#psome($(s, #kw("vis"))$)$, $v_"lit"$)$)
    arrow.r.double thick #jread($Omega$, $pi'$, $#avlit($#psome($(s, #kw("vis")')$)$, $v'_"lit"$)$)
    arrow.r.double v_"lit".#kw("lit") = v'_"lit".#kw("lit")) \
  & quad and (#jread($Omega$, $pi$, $#avlit($#psome($(s, #kw("vis"))$)$, $v_"lit"$)$)
    arrow.r.double thick #jread($Omega$, $pi'$, $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$)
    arrow.r.double v_"lit".#kw("lit") = b) \
  & quad and (#jread($Omega$, $pi$, $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$)
    arrow.r.double thick #jread($Omega$, $pi'$, $#avite($s$, $b'$, $v'$, $tau'_(i,0)$, $tau'$)$)
    arrow.r.double b = b')
$
]

The links between a borrow and its loan are read in the mixed judgements $tack.r_"ghost"$ of
$Gamma$ (_Mixed judgements_, @sec-llbca-statements): the
promise of a mutable borrow is given back at the base future type of its loan
(#box[ReorgEnd-MutableBorrow-Kill]); the content of a cyclic mutable borrow is typed at the
base future type of its loan (a cyclic mutable borrow is dead, so its own well-formedness does
not relate its content to its promise; this link is what #box[ReorgEnd-CyclicMutableBorrow]
consumes); the promises and the future types of a reserved pair are related in both
directions; and the content retained by a cyclic reserved loan is typed at the promise of its
borrow. The future types of a loan are frozen when it is created, so a link may relate, inside
a function-pointer type, a type frozen before the entry of a pointer call to a view produced
by the entry; its lifetime skeleton holds in $Gamma$, which a shared read entering a cyclic
loan, or an ending rule giving a value back to the loan, composes with facts read in $Gamma$.
The link from a shared borrow to its shared loan (which may enclose the borrow) is an ordering,
read in $Gamma$, and the shared subtyping $v ssubtype tau$, which reads its comparisons in the
mixed judgements.

The execution and simulation additionally require the lifetimes of the environment to be
valid ($#jallvalid($Gamma$, $Omega$)$, @sec-llbca-basic-defs):
$
  #penvwfvalid($cal(D)$, $Delta$, $Gamma$, $Omega$, $#kw("allowDead")$) ::=
    #penvwf($cal(D)$, $Delta$, $Gamma$, $Omega$, $#kw("allowDead")$) and #jallvalid($Gamma$, $Omega$)
$

*Definition (droppable anonymous values):* the values held by the anonymous bindings of a
persistent environment $Omega$ are forgettable outside an indirection (in the forgettability
of #llbca values, whose type comparisons are read in the mixed judgements of $Gamma$, as the
assignment, free and call rules check it; read at $plus.minus Gamma$, RC-16a, as the rest of the
invariant, since the borrows they hold are given back when their lifetimes end):
$
  #panondroppable($cal(D)$, $Delta$, $Gamma$, $Omega$) ::=
    forall b, v. thin (b, v) in Omega.#kw("bindings") arrow.r.double b = \_ arrow.r.double
    #jforgetv($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#llfalse$, $v$, p: $plus.minus Gamma$)
$

*Definition (well-formedness with held intermediates):* the environment, held intermediates
$#ov($v_h$)$ included, is well formed with valid lifetimes, the anonymous bindings of the
persistent environment $Omega$ are droppable, and the outer frames of $Omega$ are frozen (the
framing rule):
$
  #pwfheld($cal(D)$, $Delta$, $Gamma$, $#ov($v_h$)$, $Omega$) ::=
    & #penvwfvalid($cal(D)$, $Delta$, $Gamma$, $#llbcConsAnonList($#ov($v_h$)$, $Omega$)$, $#llfalse$) \
    & and #panondroppable($cal(D)$, $Delta$, $Gamma$, $Omega$) \
    & and forall p in #eoutframes($Omega$).#kw("bindings"). thin #pfrozenlfts($Gamma$, $p.2$)
$
Outside the evaluation of a tuple or constructor operand, $#ov($v_h$) = []$. Here
$#eoutframes($Omega$)$ is the part of $Omega$ after its first #eframe (the outer frames; empty if
$Omega$ has no frame):
$
  #eoutframes($[]$) ::= [] quad quad
  #eoutframes($(#ebinding($b$, $v$) :: Omega)$) ::= #eoutframes($Omega$) quad quad
  #eoutframes($(#eframe :: Omega)$) ::= Omega
$
and a value has frozen lifetimes when all its lifetimes are valid in the frozen context
$#lfrozenonly($Gamma$)$ (@sec-llbca-tyvar-ctx), the lifetimes of hidden shared loans and the
sets $Alpha_c$ stored in cyclic values excepted:
$
  #pfrozenlfts($Gamma$, $v$) ::= #jallvalid($#lfrozenonly($Gamma$)$, $#perasecyclic($#perasehidden($v$)$)$)
$
where $#perasehidden($v$)$ replaces the lifetime of every hidden shared loan of $v$ by
$emptyset$, and $#perasecyclic($v$)$ the set $Alpha_c$ stored in every cyclic value of $v$ by
$emptyset$. Both recurse through the values stored in $v$ and are overloaded on lists of values:
#[
  #show math.equation: set block(breakable: true)
  #let Eh(v) = $#perasehidden(v)$
  #let Ec(v) = $#perasecyclic(v)$
$
  & #Eh($#avvar($a$, $v$)$) ::= #avvar($a$, $#Eh($v$)$) quad quad
    #Eh($(#ov($v$))$) ::= (#Eh($#ov($v$)$)) \
  & #Eh($#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v$)$)
    ::= #avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $#Eh($v$)$) \
  & #Eh($#avcmb($ell$, $Alpha_c$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v$)$) \
  & quad ::= #avcmb($ell$, $Alpha_c$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#Eh($v$)$) \
  & #Eh($#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$)
    ::= #avvml($alpha_0$, $alpha$, $#Eh($v$)$, $tau_f$, $tau_s$) \
  & #Eh($#avfml($alpha^?$, $v$)$) ::= #avfml($alpha^?$, $#Eh($v$)$) \
  & #Eh($#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$)$)
    ::= #avsl($#kw("vis")$, $ell$, $(#kw("if") #kw("vis") #kw("then") alpha^? #kw("else") emptyset)$, $#Eh($v$)$) \
  & #Eh($#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)$)
    ::= #avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $#Eh($v_b$)$) \
  & #Eh($#avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
        $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$) \
  & quad ::= #avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $#Eh($v_c$)$,
        $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$) \
  & #Eh($#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$)$)
    ::= #avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $#Eh($v_l$)$) \
  & #Eh($#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$)
    ::= #avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $#Eh($v_c$)$) \
  & #Eh($#avbox($v$)$) ::= #avbox($#Eh($v$)$) \
  & #Eh($#avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon$)$)$)
    ::= #avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#Eh($#ov($upsilon$)$)$) \
  & #Eh($#avbot($#psome($v$)$, $tau$)$) ::= #avbot($#psome($#Eh($v$)$)$, $tau$) \
  & #Eh($#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$) ::= #avite($s$, $b$, $#Eh($v$)$, $tau_(i,0)$, $tau$) \
  & #Eh($#avlit($(s, #kw("vis"))^?$, $v_"lit"$)$) ::= #avlit($(s, #kw("vis"))^?$, $v_"lit"$) \
  & #Eh($#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$) ::= #avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$) \
  & #Eh($#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$) ::= #avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$) \
  & #Eh($#avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$) ::= #avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$) \
  & #Eh($#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$)$) ::= #avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$) \
  & #Eh($#avdsb($alpha^?$, $tau_0$, $tau$)$) ::= #avdsb($alpha^?$, $tau_0$, $tau$) \
  & #Eh($#avrb($#kw("res")$, $ell$, $alpha_0$, $alpha$, $tau_p$, $tau_s$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$)$) \
  & quad ::= #avrb($#kw("res")$, $ell$, $alpha_0$, $alpha$, $tau_p$, $tau_s$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$) \
  & #Eh($#avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$)$) \
  & quad ::= #avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$) \
  & #Eh($#avbot($#pnone$, $tau$)$) ::= #avbot($#pnone$, $tau$) \
  & #Eh($#avfnptr($f$, $#ov($tau$)$, $tau_"fn"$, $tau_("fn",0)$)$) ::= #avfnptr($f$, $#ov($tau$)$, $tau_"fn"$, $tau_("fn",0)$) \
  & #Eh($[]$) ::= [] quad quad #Eh($v :: #ov($v$)$) ::= #Eh($v$) :: #Eh($#ov($v$)$) \
  & #Ec($#avvar($a$, $v$)$) ::= #avvar($a$, $#Ec($v$)$) quad quad
    #Ec($(#ov($v$))$) ::= (#Ec($#ov($v$)$)) \
  & #Ec($#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v$)$)
    ::= #avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $#Ec($v$)$) \
  & #Ec($#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$)
    ::= #avcml($#kw("vis")$, $ell$, $emptyset$, $alpha^?$, $tau_f$, $tau_s$) \
  & #Ec($#avcmb($ell$, $Alpha_c$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v$)$) \
  & quad ::= #avcmb($ell$, $emptyset$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#Ec($v$)$) \
  & #Ec($#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$)
    ::= #avvml($alpha_0$, $alpha$, $#Ec($v$)$, $tau_f$, $tau_s$) \
  & #Ec($#avfml($alpha^?$, $v$)$) ::= #avfml($alpha^?$, $#Ec($v$)$) \
  & #Ec($#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$)$)
    ::= #avsl($#kw("vis")$, $ell$, $alpha^?$, $#Ec($v$)$) \
  & #Ec($#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)$)
    ::= #avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $#Ec($v_b$)$) \
  & #Ec($#avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$)$)
    ::= #avcrb($ell$, $emptyset$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$) \
  & #Ec($#avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
        $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$) \
  & quad ::= #avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $#Ec($v_c$)$,
        $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$) \
  & #Ec($#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$)$)
    ::= #avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $#Ec($v_l$)$) \
  & #Ec($#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$)
    ::= #avcrl($#kw("vis")$, $ell$, $emptyset$, $beta_0$, $beta$, $tau_f$, $tau_s$, $#Ec($v_c$)$) \
  & #Ec($#avbox($v$)$) ::= #avbox($#Ec($v$)$) \
  & #Ec($#avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon$)$)$)
    ::= #avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#Ec($#ov($upsilon$)$)$) \
  & #Ec($#avbot($#psome($v$)$, $tau$)$) ::= #avbot($#psome($#Ec($v$)$)$, $tau$) \
  & #Ec($#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$) ::= #avite($s$, $b$, $#Ec($v$)$, $tau_(i,0)$, $tau$) \
  & #Ec($#avlit($(s, #kw("vis"))^?$, $v_"lit"$)$) ::= #avlit($(s, #kw("vis"))^?$, $v_"lit"$) \
  & #Ec($#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$) ::= #avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$) \
  & #Ec($#avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$) ::= #avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$) \
  & #Ec($#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$)$) ::= #avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$) \
  & #Ec($#avdsb($alpha^?$, $tau_0$, $tau$)$) ::= #avdsb($alpha^?$, $tau_0$, $tau$) \
  & #Ec($#avrb($#kw("res")$, $ell$, $alpha_0$, $alpha$, $tau_p$, $tau_s$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$)$) \
  & quad ::= #avrb($#kw("res")$, $ell$, $alpha_0$, $alpha$, $tau_p$, $tau_s$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$) \
  & #Ec($#avbot($#pnone$, $tau$)$) ::= #avbot($#pnone$, $tau$) \
  & #Ec($#avfnptr($f$, $#ov($tau$)$, $tau_"fn"$, $tau_("fn",0)$)$) ::= #avfnptr($f$, $#ov($tau$)$, $tau_"fn"$, $tau_("fn",0)$) \
  & #Ec($[]$) ::= [] quad quad #Ec($v :: #ov($v$)$) ::= #Ec($v$) :: #Ec($#ov($v$)$)
$
]


*Definition (simulation invariant):* the invariant maintained by the simulation adds to
$#box[#raw("wf_held")]$ that the cyclic pairs are closed ($#pclosedcycles($Omega$)$,
@sec-llbca-reorganizations) and that every cycle of the borrow-dependency graph crosses a
pointer indirection, both on the environment with its held intermediates, and that every ghost
is frozen (below):
$
  #psiminv($cal(D)$, $Delta$, $Gamma$, $#ov($v_h$)$, $Omega$) ::=
    & #pwfheld($cal(D)$, $Delta$, $Gamma$, $#ov($v_h$)$, $Omega$) \
    & and #pclosedcycles($#llbcConsAnonList($#ov($v_h$)$, $Omega$)$) \
    & and #pborrowdepacyclic($#llbcConsAnonList($#ov($v_h$)$, $Omega$)$) \
    & and #pghostsfrozen($Gamma$)
$
*Frozen ghosts.* Every ghost is frozen:
$
  #pghostsfrozen($Gamma$) ::= #lghosts($Gamma$) subset.eq Gamma.#kw("frozen")
$
The ghosts of $Gamma$ are those of the enclosing active calls through a function pointer, which
are frozen at the entry of their call (#box[Eval-CallPtr-Body-Return],
#box[Eval-CallPtr-Body-Stop]). A ghost that is not frozen exists only inside one
#box[Eval-CallPtr-Body-Return] step: between the reorganization that introduces
it (#box[Reorg-FreshGhost]) and the entry of its call, and between the return of its call and
the end of the step, which ends it (its last premise reorganizes to the input context, for which
the ghost is fresh). The simulation never emits #box[Reorg-FreshGhost] for a BC step, and each
of the other steps preserves $#pghostsfrozen($Gamma$)$ (ending removes the ended ghosts together
with the frozen lifetimes, and the lifetime substitutions fix the frozen lifetimes, hence the
ghosts), so the conjunct holds at every statement boundary of the simulation.

*Returned ghosts.* Inside an #box[Eval-CallPtr-Body-Return] step, where a ghost may not be frozen, the
proofs use the weaker property that a ghost that is not frozen has no live lifetime below it but
itself:
$
  #preturnedghostmin($Gamma$) ::= forall g in #lghosts($Gamma$) without Gamma.#kw("frozen"). thin
    forall x. thin #jlftlive($Gamma$, $x$) and #jlftle($Gamma$, $x$, $g$) arrow.r.double x = g
$
It follows from #pghostsfrozen($Gamma$), which leaves no ghost that is not frozen. The ghosts
that are frozen (those of the enclosing active calls) are not constrained by it.

The number of pointer indirections that a read along a projection sequence crosses counts the
dereferences $*$ and the entries $#pcycle$ into a cyclic mutable borrow (a cyclic mutable borrow
is a dead mutable borrow that still holds its value); the other projections stay at the address
of their parent, including the entry $#ploan$ into the value retained by an RL or a CRL:
$
  & #pderefcount($*$) ::= 1 quad quad #pderefcount($#pcycle$) ::= 1 quad quad
    #pderefcount($#ploan$) ::= 0 quad quad #pderefcount($#pbot$) ::= 0 \
  & #pderefcount($#pvar$) ::= 0 quad quad #pderefcount($.f$) ::= 0 quad quad
    #pderefcount($#pif$) ::= 0 quad quad
    #pderefcount($Pi$) ::= sum_(e in Pi) #pderefcount($e$)
$
The two ends of a dependency edge are recognized by:
$
  & #ptomutorcycborrow($#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v_c$)$) ::= #psome($(ell, v_c)$) \
  & #ptomutorcycborrow($#avcmb($ell$, $Alpha_c$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$) ::= #psome($(ell, v_c)$) \
  & #ptomutorcycborrow($v$) ::= #pnone quad "otherwise" \
  & #ptoborrowcurrent($#avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
        $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$) ::= #psome($(ell, v_c)$) \
  & #ptoborrowcurrent($#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$)
    ::= #psome($(ell, v_c)$) \
  & #ptoborrowcurrent($v$) ::= #ptomutorcycborrow($v$) quad "otherwise" \
  & #ptomutorcycloan($#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$) ::= #psome($ell$) \
  & #ptomutorcycloan($#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$) ::= #psome($ell$) \
  & #ptomutorcycloan($#avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
        $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$) ::= #psome($ell$) \
  & #ptomutorcycloan($#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$)
    ::= #psome($ell$) \
  & #ptomutorcycloan($v$) ::= #pnone quad "otherwise"
$
A direct borrow dependency $#pdirectborrowdep($Omega$, $ell$, $ell'$, $n$)$ states that the
mutable (ordinary, cyclic or reserved) borrow $ell'$, or its loan, lies $n$ pointer indirections
below the current value of the exclusive borrow $ell$; $#pborrowdep($Omega$, $ell$, $ell'$, $n$)$
is its transitive closure, counted. They are the least relations such that (the metavariables are
universally quantified):
#[
  #show math.equation: set block(breakable: true)
$
  & "(BorrowDep-Borrow)" quad #jread($Omega$, $pi$, $v_b$)
    arrow.r.double #ptoborrowcurrent($v_b$) = #psome($(ell, v)$)
    arrow.r.double #jreadty($v$, $Pi$, $v'$) \
  & quad arrow.r.double #pmutborrowid($v'$) = #psome($ell'$)
    arrow.r.double n = 1 + #pderefcount($Pi$)
    arrow.r.double #pdirectborrowdep($Omega$, $ell$, $ell'$, $n$) \
  & "(BorrowDep-Loan)" quad #jread($Omega$, $pi$, $v_b$)
    arrow.r.double #ptoborrowcurrent($v_b$) = #psome($(ell, v)$)
    arrow.r.double #jreadty($v$, $Pi$, $v_l$) \
  & quad arrow.r.double #ptomutorcycloan($v_l$) = #psome($ell'$)
    arrow.r.double n = #pderefcount($Pi$)
    arrow.r.double #pdirectborrowdep($Omega$, $ell$, $ell'$, $n$) \
  & #pdirectborrowdep($Omega$, $ell$, $ell'$, $n$) arrow.r.double #pborrowdep($Omega$, $ell$, $ell'$, $n$) \
  & "(BorrowDep-Trans)" quad n = n_0 + m
    arrow.r.double #pborrowdep($Omega$, $ell$, $ell''$, $n_0$) \
  & quad arrow.r.double #pborrowdep($Omega$, $ell''$, $ell'$, $m$)
    arrow.r.double #pborrowdep($Omega$, $ell$, $ell'$, $n$)
$
]
The borrow dependencies are acyclic when every cycle crosses at least one indirection (cycles
themselves cannot be forbidden: #box[ReorgEnd-MutableBorrow-Cyclic] creates cyclic pairs):
$
  #pborrowdepacyclic($Omega$) ::= forall ell, n. thin #pborrowdep($Omega$, $ell$, $ell$, $n$)
    arrow.r.double 0 < n
$

= Type-variable context <sec-llbca-tyvar-ctx>

An #llbca type-variable context $Delta$ contains a partial map from
type-variable names to concrete BC types and a set of the same
$#kw("Copy")$, $#kw("Move")$, $#kw("Forget")$, and $#kw("Callable")$ constraints used by BC:
$
  Delta.#kw("types") : #kw("String") arrow #kw("Option") thin tau
$
We write $Delta[a] = tau$ when the map contains $a arrow.r tau$, and
$a in Delta$ when such a $tau$ exists. The BC context $#tobc($Delta$)$ has the
domain of this map as its declared-name set and preserves the constraint set.
The empty type-variable context $emptyset$ has an empty map and no constraints.

*Definition (frozen context):* the frozen context $#lfrozenonly($Gamma$)$ is the BC lifetime
context whose live and frozen lifetimes are the frozen lifetimes of $Gamma$, and whose
constraints are all the orderings between them derivable in $Gamma$:
$
  #lfrozenonly($Gamma$) ::= & {#kw("live") = Gamma.#kw("frozen"), thin
    #kw("frozen") = Gamma.#kw("frozen"), \
  & #h(0.6em) #kw("constraints") = {alpha <= beta | (alpha, beta) in Gamma.#kw("frozen") times Gamma.#kw("frozen"),
      #jlftle($Gamma$, $alpha$, $beta$)}}
$

*Definition (well-formed type-variable context):* the concretizations $Delta[a]$ contain no
type variable and no symbolic identifier, are well formed in BC, have only nonempty frozen
lifetimes, and satisfy the $#kw("Copy")$, $#kw("Move")$ and $#kw("Forget")$ constraints of
$a$, the latter outside an indirection in the frozen context $#lfrozenonly($Gamma$)$, which
retains the frozen lifetimes of $Gamma$ and every ordering between them derivable in $Gamma$.
The condition covers every concretization, including those which the environment does not use.
$
  #ptyvarwf($cal(D)$, $Delta$, $Gamma$) ::=
    & (forall a, tau. thin Delta[a] = tau arrow.r.double #pnovar($tau$)) \
    & and (forall a, tau. thin Delta[a] = tau arrow.r.double #symbof($tau$) = emptyset) \
    & and (forall a, tau. thin Delta[a] = tau arrow.r.double #pwellformed($cal(D)$, $emptyset$, $tau$)) \
    & and (forall a, tau. thin Delta[a] = tau arrow.r.double #jallfrozen($Gamma$, $tau$)) \
    & and (forall a. thin #jtycopy($Delta$, $a$) arrow.r.double
        exists tau. thin Delta[a] = tau and #pcopyable($emptyset$, $tau$)) \
    & and (forall a. thin #jtymove($Delta$, $a$) arrow.r.double
        exists tau. thin Delta[a] = tau and #pmoveable($cal(D)$, $emptyset$, $tau$)) \
    & and (forall a. thin #jtyforget($Delta$, $a$) arrow.r.double
        exists tau. thin Delta[a] = tau
        and #jforgetbc($cal(D)$, $emptyset$, $#lfrozenonly($Gamma$)$, $emptyset$, $#llfalse$, $tau$))
$
Here $#pnovar($tau$)$ states that $tau$ contains no type variable, layout annotations included,
and $#jallfrozen($Gamma$, $tau$)$ that every lifetime of $tau$ outside the layout annotations is
frozen in $Gamma$ or bound by an enclosing function-pointer type. Unlike
$#jallfrozendeep($Gamma$, $tau$)$, it does not open the binders of function pointers: their
bound lifetimes are accepted as they are (by $#pfrozenorbound($Gamma$, $kappa^?$)$, where $kappa^?$
may be bound), and the free lifetimes of their constraints must be frozen.
#[
  #show math.equation: set block(breakable: true)
  #let Nv(t) = $#pnovar(t)$
$
  & #Nv($tau_"lit"$) ::= top quad quad #Nv($a$) ::= #kw("false") \
  & #Nv($(#ov($tau$))$) ::= forall tau in #ov($tau$). thin #Nv($tau$) \
  & #Nv($#tmutb($kappa^?$, $tau_p$, $tau_c$)$) ::= #Nv($tau_p$) and #Nv($tau_c$) \
  & #Nv($#tshrb($kappa^?$, $tau$)$) ::= #Nv($tau$) quad quad
    #Nv($#tmutl($kappa^?$, $tau$)$) ::= #Nv($tau$) \
  & #Nv($#tshrl($kappa^?$, $tau$)$) ::= #Nv($tau$) \
  & #Nv($#tresl($kappa^?$, $tau_p$, $tau_c$, $kappa'^?$, $tau_f$)$) ::=
    #Nv($tau_p$) and #Nv($tau_c$) and #Nv($tau_f$) \
  & #Nv($#tresb($kappa^?$, $tau_p$, $kappa'^?$, $tau_f$)$) ::= #Nv($tau_p$) and #Nv($tau_f$) \
  & #Nv($#tbox($tau$)$) ::= #Nv($tau$) quad quad
    #Nv($#tadt[$Tau$][$#ov($kappa^?$)$][$#ov($tau$)$]$) ::= forall tau in #ov($tau$). thin #Nv($tau$) \
  & #Nv($#tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon$)$)$) ::=
    (forall tau in #ov($tau$). thin #Nv($tau$)) and forall upsilon in #ov($upsilon$). thin #Nv($upsilon$) \
  & #Nv($#tbot($tau$)$) ::= #Nv($tau$) \
  & #Nv($#tfnptr($n$, $C$, $#ov($tau_k$)$, $tau$)$) ::= (forall tau' in #ov($tau_k$). thin #Nv($tau'$)) and #Nv($tau$) \
  & #Nv($#tsymb($s$, $tau_"lit"$)$) ::= top \
  & #Nv($#tite($s$, $tau_0$, $tau_1$)$) ::= #Nv($tau_0$) and #Nv($tau_1$)
$
$
  & #pfrozenorbound($Gamma$, $#lbound($d$, $i$)$) ::= top quad quad
    #pfrozenorbound($Gamma$, $alpha^?$) ::= alpha^? in Gamma.#kw("frozen")
$
$
  & #jallfrozen($Gamma$, $tau_"lit"$) ::= top quad quad #jallfrozen($Gamma$, $a$) ::= top \
  & #jallfrozen($Gamma$, $(#ov($tau$))$) ::= forall tau in #ov($tau$). thin #jallfrozen($Gamma$, $tau$) \
  & #jallfrozen($Gamma$, $#tmutb($kappa^?$, $tau_p$, $tau_c$)$) \
  & quad ::= #pfrozenorbound($Gamma$, $kappa^?$) and #jallfrozen($Gamma$, $tau_p$) and #jallfrozen($Gamma$, $tau_c$) \
  & #jallfrozen($Gamma$, $#tshrb($kappa^?$, $tau$)$) ::=
    #pfrozenorbound($Gamma$, $kappa^?$) and #jallfrozen($Gamma$, $tau$) \
  & #jallfrozen($Gamma$, $#tmutl($kappa^?$, $tau$)$) ::=
    #pfrozenorbound($Gamma$, $kappa^?$) and #jallfrozen($Gamma$, $tau$) \
  & #jallfrozen($Gamma$, $#tshrl($kappa^?$, $tau$)$) ::=
    #pfrozenorbound($Gamma$, $kappa^?$) and #jallfrozen($Gamma$, $tau$) \
  & #jallfrozen($Gamma$, $#tresl($kappa^?$, $tau_p$, $tau_c$, $kappa'^?$, $tau_f$)$) \
  & quad ::= #pfrozenorbound($Gamma$, $kappa^?$) and #pfrozenorbound($Gamma$, $kappa'^?$) \
  & quad and #jallfrozen($Gamma$, $tau_p$) and #jallfrozen($Gamma$, $tau_c$) and #jallfrozen($Gamma$, $tau_f$) \
  & #jallfrozen($Gamma$, $#tresb($kappa^?$, $tau_p$, $kappa'^?$, $tau_f$)$) \
  & quad ::= #pfrozenorbound($Gamma$, $kappa^?$) and #pfrozenorbound($Gamma$, $kappa'^?$) \
  & quad and #jallfrozen($Gamma$, $tau_p$) and #jallfrozen($Gamma$, $tau_f$) \
  & #jallfrozen($Gamma$, $#tbox($tau$)$) ::= #jallfrozen($Gamma$, $tau$) \
  & #jallfrozen($Gamma$, $#tadt[$Tau$][$#ov($kappa^?$)$][$#ov($tau$)$]$) \
  & quad ::= (forall kappa^? in #ov($kappa^?$). thin #pfrozenorbound($Gamma$, $kappa^?$))
    and forall tau in #ov($tau$). thin #jallfrozen($Gamma$, $tau$) \
  & #jallfrozen($Gamma$, $#tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon$)$)$) ::=
    forall upsilon in #ov($upsilon$). thin #jallfrozen($Gamma$, $upsilon$) \
  & #jallfrozen($Gamma$, $#tbot($tau$)$) ::= top \
  & #jallfrozen($Gamma$, $#tfnptr($n$, $C$, $#ov($tau_k$)$, $tau$)$) ::=
    (forall alpha in #plfts($C$). thin alpha in Gamma.#kw("frozen")) \
  & quad and (forall tau' in #ov($tau_k$). thin #jallfrozen($Gamma$, $tau'$)) and #jallfrozen($Gamma$, $tau$) \
  & #jallfrozen($Gamma$, $#tsymb($s$, $tau_"lit"$)$) ::= top \
  & #jallfrozen($Gamma$, $#tite($s$, $tau_0$, $tau_1$)$) ::=
      #jallfrozen($Gamma$, $tau_0$) and #jallfrozen($Gamma$, $tau_1$)
$

]
$#plfts($C$)$ is the set of the free lifetimes of $C$. The lifetime conjuncts of
$#ptyvarwf($cal(D)$, $Delta$, $Gamma$)$ are read in $Gamma$: the concretizations established by
#box[Eval-CallPtr-Body-Return] are collapses, whose ghost $gamma$ is live (and frozen in the
body) in $Gamma$ but dead in $#lghost($Gamma$)$.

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
      $#jreadty($(#avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon_f$)$))$, $.f :: Pi$, $v'$)$,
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
      $#jwritety($(#avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon_f$)$))$, $.f :: Pi$, $v_"new"$,
        $(#avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$,
          $(upsilon_0, ..., upsilon', ..., upsilon_m)$))$)$,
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
          $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon_f$)$))$,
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
          $#ov($upsilon_f$)$))$, $.f :: P$, $Alpha'$, $pi'$)$,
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
    $ #tobc($(#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$))$) $,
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
    $ #tobc($(#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$))$) $,
      $::=$, $ #tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$) $,
    $ #tobc($(#avcrl($#lltrue$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$))$) $,
      $::=$, $ #tmutl($beta$, $#platest($tau_f$, $tau_s$)$) $,
    $ #tobc($(#avcrl($#llfalse$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$))$) $,
      $::=$, $ #platest($tau_f$, $tau_s$) $,
    $ #tobc($(#avbox($v$))$) $, $::=$, $ #tbox($#tobc($v$)$) $,
    $ #tobc($(#avadt($Tau$, $n$, $#lltrue$, $#ov($alpha^?$)^?$,
        $#ov($tau$)$, $#ov($upsilon_i$)$))$) $,
      $::=$, $ #tcons($Tau$, $n$, $#ov($tau$)$, $#ov($#tobc($upsilon_i$)$)$) $,
    $ #tobc($(#avadt($Tau$, $n$, $#llfalse$, $(#psome($#ov($alpha^?$)$))$,
        $#ov($tau$)$, $#ov($upsilon$)$))$) $,
      $::=$, $ #tadt($Tau$, $#ov($alpha^?$)$, $#ov($tau$)$) $,
    $ #tobc($(#avadt($Tau$, $n$, $#llfalse$, $#pnone$,
        $#ov($tau$)$, $#ov($upsilon$)$))$) $,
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
#psharedcore($#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$)$) &::=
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
#psharedcore($#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v$)$) &::= #psharedcore($v$) \
#psharedcore($#avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon_i$)$)$) &::=
  #tcons($Tau$, $n$, $#ov($tau$)$, $#ov($#psharedcore($upsilon_i$)$)$) \
#psharedcore($#avbot($#pnone$, $tau$)$) &::= #tbot($tau$) \
#psharedcore($#avbot($#psome($v$)$, $tau$)$) &::= #psharedcore($v$) \
#psharedcore($#avfnptr($f$, $#ov($tau$)$, $tau_"fn"$, $tau_("fn",0)$)$) &::= tau_("fn",0) \
#psharedcore($#avite($s$, $#lltrue$, $v$, $tau_(i,0)$, $tau$)$) &::= #tite($s$, $#psharedcore($v$)$, $tau_(i,0)$) \
#psharedcore($#avite($s$, $#llfalse$, $v$, $tau_(i,0)$, $tau$)$) &::= #tite($s$, $tau_(i,0)$, $#psharedcore($v$)$)
$
]

*Definition (core comparison, RC-20):* the core $#psharedcore($v$)$ of a value holding a function
pointer is $tau_("fn",0)$ at that pointer, while the views of the pointer are the types at which
it can be pinned: the two types of a pointer are pinned independently, and no type is below all
its pinned views. The pinned initial current view $tau_(c,0)$ of a dead or cyclic mutable borrow
is therefore compared with the current views up to its function-pointer types. $#pfnerase($tau$)$
replaces every function-pointer type in $tau$ by a placeholder and is applied to the component
types under every other type constructor, except the layout annotations (the type carried by
$bot$ and the type arguments of a constructor application), which are kept:
$
  #pfnerase($#tfnptr($n$, $C$, $#ov($tau$)$, $tau$)$) ::= #tfnptr($0$, $emptyset$, $$, $()$)
$
and
$
  #jssubcore($cal(D)$, $Delta$, $Gamma$, $tau_0$, $tau$) ::= exists tau_m. thin
    #pfnerase($tau_0$) = #pfnerase($tau_m$) and #jcompat($cal(D)$, $tau_0$, $tau_m$)
    and #pwellformed($cal(D)$, $#tobc($Delta$)$, $tau_m$)
    and #jssubmixed($cal(D)$, $Delta$, $Gamma$, $tau_m$, $tau$)
$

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
  #phas_type_mixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v$, $tau$, g: $G$, p: $epsilon$)
  &::= #jsubmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#tobc($v$)$, $tau$, g: $G$, p: $epsilon$).
$
This is the member of the mixed judgements (_Mixed judgements_,
@sec-llbca-statements) for the typing of values, at every polarity $epsilon$; as there, we
write $#phas_type_mixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v$, $tau$)$ for its instance at
$G = #lghosts($Gamma$)$ and $epsilon = circle.small$. Every typing of a value in the rules and in the invariant of #llbca is
read in it (in #box[Forgettable-ReservedLoan], in the lifted $#lkill($Gamma$, $alpha^?$)$ at
$G = #lghosts($Gamma$)$ and at the polarity of the forgettability).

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
    $& #jallvalid($Gamma$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$)$) \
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
    $& #jallvalid($Gamma$, avadt($Tau$, $n$, $#kw("cons")$, $#pnone$, $#ov($tau$)$, $#ov($upsilon_k$)$)) \
    & quad ::= forall k. #jallvalid($Gamma$, $upsilon_k$)$,
    $& #jallvalid($Gamma$, avadt($Tau$, $n$, $#kw("cons")$, $(#psome($#ov($alpha^?_i$)$))$, $#ov($tau_j$)$, $#ov($upsilon_k$)$)) \
    & quad ::= (forall i. #plftvalid($Gamma$, $alpha^?_i$))
      and (forall j. #jallvalid($Gamma$, $tau_j$)) \
    & quad and forall k. #jallvalid($Gamma$, $upsilon_k$).$,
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
$#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $v$, p: $epsilon$)$ mirrors BC
forgettability. Like it, it is a member of the mixed judgements (_Mixed judgements_,
@sec-llbca-statements), at a polarity $epsilon$ which all its rules pass unchanged to their
premises: its premises on BC types are read in the mixed forgettability
$tack.r_"ghost"$ of $Gamma$ at $epsilon$, its give-back comparisons (#box[Forgettable-MutableBorrow],
#box[Forgettable-CyclicMutableBorrow]) and the typing of the content of a reserved loan
(#box[Forgettable-ReservedLoan]) in the mixed subtyping at $G = #lghosts($Gamma$)$ and $epsilon$ (in the
lifted $#lkill($Gamma$, $beta^?$)$ and $#lkill($Gamma$, $alpha^?$)$ for the first and the last, so
that the give-back of #box[Forgettable-MutableBorrow] is the premise of
#box[ForgettableMixed-MutableBorrow] at $G = #lghosts($Gamma$)$; at $epsilon = plus.minus Gamma$
the protection context stays the $Gamma$ of the judgement, as for the links read in a killed
context), and its lifetime premises in $Gamma$. We do not write $epsilon = circle.small$. The
evaluation rules read it at $circle.small$; the invariant ($#box[#raw("wf_value")]$,
$#box[#raw("anon_droppable")]$, the reserved-loan clause of $#box[#raw("endable_dying")]$) and
the subtyping rules which re-establish it read it at $plus.minus Gamma$ (RC-16a): a forgotten
mutable borrow is given back to its promise when its lifetime ends, a write-back, which is a
link (RC-12).

*Definition (shared subtyping of an #llbca value as a BC type):*\
The judgement $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v$, $tau$)$ does not
simply delegate the work to BC's shared subtyping.
Live mutable/shared borrows use their stored initial lifetime/type views.
Dead and cyclic mutable/shared borrows use their retained lifetime and their
pinned initial type views; no rule looks up a matching loan.
Its premises comparing types (a pinned type $tau_0$, $tau_(p,0)$, $tau_(c,0)$, $tau_(f,0)$
or $tau_(i,0)$ against another type, a loan's future type, frozen when the loan
is created, against a view, and a literal against its type) are read in the mixed shared
subtyping $#jssubmixed($cal(D)$, $Delta$, $Gamma$, $tau$, $tau'$)$ (see _Mixed judgements_,
@sec-llbca-statements): their lifetime skeleton in $Gamma$ and their function-pointer types in
the typing context $#lghost($Gamma$)$. The premises which compare a view of a value that the
shared view reaches (the initial view $tau_0$ of a shared borrow, live or dead, against the view
of the borrow, a loan's future type $tau_"&"$ against the view of the loan, and the current
snapshot $tau_"&"$ of a cyclic reserved borrow against its current view) are read at the
polarity $plus.minus Gamma_b$, as the pins (RC-18). A later shared read composes such a premise
with the shared view of the value it describes (#box[SharedSubtypeMixed-Trans]): a pin of a
function pointer in that value is preserved by a comparison at $plus.minus Gamma_b$ (#box[SharedSubtypeMixed-FnPtr-Link]
leaves, protected in $Gamma_b$, or #box[SharedSubtypeMixed-FnPtr-Pos]), not by one at
$circle.small$, which reads the whole function-pointer comparison in $#lkill($Gamma$, $G$)$
without protection. The promise premise $tau'_f ssubtype tau_(f,0)$ of a reserved borrow, live
or cyclic, is read at $plus.minus Gamma_b$ too (RC-18c): together with the view premise it
compares the reserved-borrow type built from the pins of the borrow
($#tresb($alpha_0$, $tau_p$, $beta_0$, $tau_(f,0)$)$, resp.
$#tmutb($beta_0$, $tau_(f,0)$, $tau_p$)$) with the view as a whole, and a shared read which
reflects the view on the type of the borrow composes this comparison with the shared view of
the value; the invariant already relates the future type to the pin at $plus.minus Gamma$
($tau_f <= tau_(f,0)$ in $#box[#raw("wf_value")]$). The other type premises (the promise
$tau_(p,0)$ of a mutable borrow, the
literal, the initial view $tau_(i,0)$ of the branch not taken, the current view of an activated
reserved loan and the core comparison) describe no value that a shared read reaches through the
view, and stay at $circle.small$. A function pointer is instead anchored on its pin
(#box[SharedSubtype-FnPtr]): the view is checked against the signature of the function itself,
at the polarity $plus.minus$, with $#kw("allowDead") = #lltrue$; the pointer keeps $tau_("fn",0)$, its
shared core. The lifetime premises ($Gamma tack.r alpha_0 >= beta^?$,
...) and the other premises are read in $Gamma$.

The judgement carries a _protection context_ $Gamma_b$, written
$#jshared_type($cal(D)$, $Delta$, $Gamma$, $v$, $tau$, prot: $Gamma_b$)$: the pins of
#box[SharedSubtype-FnPtr] are read in $Gamma$ and protected in $Gamma_b$
($#ppin($cal(D)$, $Delta$, $Gamma$, $f$, $#ov($tau$)$, $tau'$, $#lltrue$, prot: $Gamma_b$)$).
Every rule passes $Gamma_b$ unchanged to its premises; in particular
#box[SharedSubtype-MutableLoan-Right] reads its premise in $#lkill($Gamma$, $alpha^?$)$ but keeps
protecting it in $Gamma_b$, as the payload of a virtual mutable loan (see _Protection context_
in _Mixed judgements_). We write $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v$, $tau$)$ for
$#jshared_type($cal(D)$, $Delta$, $Gamma$, $v$, $tau$, prot: $Gamma$)$: every use of the
judgement outside its own rules starts with $Gamma_b = Gamma$.

#[
  #show figure: set block(breakable: true)
  #figure(
    grid(
      columns: 2,
      column-gutter: 1.5em,
      row-gutter: 1.5em,
    $ #nrule(
      name: [SharedSubtype-Literal],
      $#jssubmixed($cal(D)$, $Delta$, $Gamma$,
        $l i t$, $tau_"lit"$)$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$,
        $#avliteral($#kw("transparent")$, $l i t$)$, $tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Var],
      $a in Delta$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$, $#avvar($a$, $v$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableBorrow],
      $Gamma tack.r alpha_0 >= beta^?$,
      $#jssubmixed($cal(D)$, $Delta$, $Gamma$, $tau'_p$, $tau_(p,0)$)
        quad #jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$, $v_c$, $tau'_c$)$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$,
        $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v_c$)$,
        $#tmutb($beta^?$, $tau'_p$, $tau'_c$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-CyclicMutableBorrow],
      $Gamma tack.r alpha^? >= beta^?$,
      $cal(D), Delta, Gamma tack.r_"ghost" tau'_p ssubtype tau_(p,0)
        quad #jssubcore($cal(D)$, $Delta$, $Gamma$, $tau_(c,0)$, $tau'_c$)$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$,
        $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$,
        $#tmutb($beta^?$, $tau'_p$, $tau'_c$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-DeadMutableBorrow],
      $Gamma tack.r alpha^? >= beta^?$,
      $cal(D), Delta, Gamma tack.r_"ghost" tau'_p ssubtype tau_(p,0)$,
      $#jssubcore($cal(D)$, $Delta$, $Gamma$, $tau_(c,0)$, $tau'_c$)$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$,
        $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$)$,
        $#tmutb($beta^?$, $tau'_p$, $tau'_c$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedBorrow],
      $Gamma tack.r alpha_0 >= beta^?
        quad cal(D), Delta, Gamma tack.r_"ghost"^(plus.minus Gamma_b) tau_0 ssubtype tau'$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$,
        $#avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$,
        $#tshrb($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-DeadSharedBorrow],
      $Gamma tack.r alpha^? >= beta^?
        quad cal(D), Delta, Gamma tack.r_"ghost"^(plus.minus Gamma_b) tau_0 ssubtype tau'$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$,
        $#avdsb($alpha^?$, $tau_0$, $tau$)$,
        $#tshrb($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan],
      $Gamma tack.r alpha_0 <= beta^?$,
      $tau_"&" in tau_f :: tau_s$,
      $cal(D), Delta, Gamma tack.r_"ghost"^(plus.minus Gamma_b) #tmutl($beta^?$, $tau_"&"$) ssubtype tau'$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$,
        $#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$,
        $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-VirtualMutableLoan],
      $Gamma tack.r alpha_0 <= beta^?$,
      $tau_"&" in tau_f :: tau_s$,
      $cal(D), Delta, Gamma tack.r_"ghost"^(plus.minus Gamma_b) #tmutl($beta^?$, $tau_"&"$) ssubtype tau'$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$,
        $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$,
        $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-CyclicMutableLoan],
      $tau_"&" in tau_f :: tau_s$,
      $cal(D), Delta, Gamma tack.r_"ghost"^(plus.minus Gamma_b) #tmutl($beta^?$, $tau_"&"$) ssubtype tau'$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$,
        $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$,
        $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-FakeMutableLoan],
      $Gamma tack.r alpha^? <= beta^?
        quad #jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$, $v$, $tau'$)$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$,
        $#avfml($alpha^?$, $v$)$,
        $#tmutl($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-VirtualMutableLoan-Skip],
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$, $v$, $tau'$)$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$,
        $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$,
        $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-FakeMutableLoan-Skip],
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$, $v$, $tau'$)$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$,
        $#avfml($alpha^?$, $v$)$,
        $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan],
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$, $v$, $tau'$)$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$, $#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$)$,
        $#tshrl($beta^?$, $tau'$)$)$,
    ) $,
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-ReservedBorrow],
      $Gamma tack.r alpha_0 <= alpha'^? quad Gamma tack.r beta_0 >= beta'^?$,
      $tau_"&" in tau_p :: tau_s
        quad #jssubmixed($cal(D)$, $Delta$, $Gamma$, $tau'_f$, $tau_(f,0)$, p: $plus.minus Gamma_b$)$,
      $#jssubmixed($cal(D)$, $Delta$, $Gamma$,
        $#tresb($alpha'^?$, $tau_"&"$, $beta'^?$, $tau'_f$)$, $tau$, p: $plus.minus Gamma_b$)$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$,
        $#avrb($#kw("res")$, $ell$, $alpha_0$, $alpha$, $tau_p$, $tau_s$,
          $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$)$, $tau$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-CyclicReservedBorrow],
      $Gamma tack.r beta_0 >= beta'^? quad tau_"&" in tau_p :: tau_s$,
      $#jssubmixed($cal(D)$, $Delta$, $Gamma$, $tau'_f$, $tau_(f,0)$, p: $plus.minus Gamma_b$)
        quad #jssubmixed($cal(D)$, $Delta$, $Gamma$, $tau_"&"$, $tau'_c$, p: $plus.minus Gamma_b$)$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$,
        $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$)$,
        $#tmutb($beta'^?$, $tau'_f$, $tau'_c$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-ActivatedReservedBorrow],
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$, $v_b$,
        $#tmutb($beta'^?$, $tau'_f$, $tau'_p$)$)$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$,
        $#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)$,
        $#tresb($alpha'^?$, $tau'_p$, $beta'^?$, $tau'_f$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-ActivatedReservedBorrow-Skip],
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$, $v_b$, $tau$)$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$,
        $#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)$, $tau$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-ReservedBorrow-Right],
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$, $v$,
        $#tmutb($beta^?$, $tau_f$, $tau_p$)$)$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$, $v$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-ReservedLoan],
      $Gamma tack.r alpha_0 >= alpha'^? quad Gamma tack.r beta_0 <= beta'^?$,
      $#jcompat($cal(D)$, $tau_p$, $tau'_p$)
        quad #jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$, $v_c$, $tau'_c$)$,
      $tau_"&" in tau_f :: tau_s$,
      $#jssubmixed($cal(D)$, $Delta$, $Gamma$,
        $#tresl($alpha'^?$, $tau'_p$, $tau'_c$, $beta'^?$, $tau_"&"$)$, $tau$, p: $plus.minus Gamma_b$)$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$,
        $#avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
          $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$, $tau$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-CyclicReservedLoan],
      $Gamma tack.r beta_0 <= beta'^? quad tau_"&" in tau_f :: tau_s$,
      $#jssubmixed($cal(D)$, $Delta$, $Gamma$,
        $#tmutl($beta'^?$, $tau_"&"$)$, $tau$, p: $plus.minus Gamma_b$)$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$,
        $#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$,
        $tau$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-ActivatedReservedLoan],
      $Gamma tack.r #ldead($alpha'^?$)$,
      $#jcompat($cal(D)$, $tau_p$, $tau'_p$)
        quad #jssubmixed($cal(D)$, $Delta$, $Gamma$, $tau_c$, $tau'_c$)$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$, $v_l$,
        $#tmutl($beta'^?$, $tau'_f$)$)$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$,
        $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$)$,
        $#tresl($alpha'^?$, $tau'_p$, $tau'_c$, $beta'^?$, $tau'_f$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-ActivatedReservedLoan-Skip],
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$, $v_l$, $tau$)$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$,
        $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$)$, $tau$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-ReservedLoan-Dead-Right],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jcompat($cal(D)$, $tau_p$, $tau_c$)
        quad #jcompat($cal(D)$, $tau_c$, $tau_f$)$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$, $v$,
        $#tmutl($beta^?$, $tau_f$)$)$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$, $v$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$)$,
    ) $),
    $ #nrule(
      name: [SharedSubtype-Box],
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$, $v$, $tau'$)$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$, $#avbox($v$)$, $#tbox($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Tuple],
      $forall i. quad #jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$, $v_i$, $tau'_i$)$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$,
        $(#ov($v_i$))$, $(#ov($tau'_i$))$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-FnPtr],
      $tau' = #tfnptr($n$, $C'$, $#ov($tau'_k$)$, $tau'_"out"$)
        quad #ppin($cal(D)$, $Delta$, $Gamma$, $f$, $#ov($tau$)$, $tau'$, $#lltrue$, prot: $Gamma_b$)$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$,
        $#avfnptr($f$, $#ov($tau$)$, $tau_"fn"$, $tau_("fn",0)$)$, $tau'$)$,
    ) $),
    $ #nrule(
      name: [SharedSubtype-Bot-Bot],
      $#jcompat($cal(D)$, $tau$, $tau_b$)$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$, $#avbot($v^?$, $tau$)$,
        $#tbot($tau_b$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot-Enter],
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$, $v$, $tau'$)$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$, $#avbot($v$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot],
      $cal(D) tack.r v ~ tau_b$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$, $v$, $#tbot($tau_b$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Left],
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$, $v$, $tau'$)$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$, $#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan-Right],
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma."kill"(alpha^?)$, $v$, $tau'$)$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$, $v$, $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Right],
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$, $v$, $tau'$)$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$, $v$, $#tshrl($alpha^?$, $tau'$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-Adt],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#ov($alpha'^?_i$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length")$,
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $n < #dfield($T_d$, "constructors").#kw("length")$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha'^?_i,
        #dat($T_d$, "typeVars", $j$) |-> tau'_j}$,
      $#ov($upsilon_k$).#kw("length") =
        #dcons($T_d$, $n$).#kw("fields").#kw("length")$,
      $forall k. quad #jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$, $upsilon_k$,
        tsubst($sigma$, dconsfield($T_d$, $n$, $k$)))$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$,
        avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau_j$)$, $#ov($upsilon_k$)$),
        $#tadt[$Tau$][$#ov($alpha'^?_i$)$][$#ov($tau'_j$)$]$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-Cons],
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $#ov($upsilon_k$).#kw("length") = #ov($mu_k$).#kw("length")$,
      $forall k. quad #jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$, $upsilon_k$, $mu_k$)$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$,
        avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau_j$)$, $#ov($upsilon_k$)$),
        tcons($Tau$, $n$, $#ov($tau'_j$)$, $#ov($mu_k$)$))$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-Symbolic-Elim],
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$,
        $#avlit($#pnone$, $v_"lit"$)$, $tau_"lit"$)$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$,
        $#avlit($#psome($(s, #kw("vis"))$)$, $v_"lit"$)$, $tau_"lit"$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-SymbolicSubtype],
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$,
        $#avlit($#pnone$, $v_"lit"$)$, $tau_"lit"$)$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$,
        $#avlit($#psome($(s, #kw("vis"))$)$, $v_"lit"$)$,
        $#tsymb($s$, $tau_"lit"$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-IfThenElse-True],
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$, $v$, $tau'_0$)
        quad cal(D), Delta, Gamma tack.r_"ghost" tau_(i,0) ssubtype tau'_1$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$,
        $#avite($s$, $#lltrue$, $v$, $tau_(i,0)$, $tau$)$, $#tite($s$, $tau'_0$, $tau'_1$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-IfThenElse-False],
      $cal(D), Delta, Gamma tack.r_"ghost" tau_(i,0) ssubtype tau'_0
        quad #jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$, $v$, $tau'_1$)$,
      $#jshared_type(prot: $Gamma_b$, $cal(D)$, $Delta$, $Gamma$,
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
Its premises comparing BC types (subtyping, shared subtyping, typing of a value, subtype
sequences) are read in the mixed judgements $tack.r_"ghost"$ of $Gamma$ (_Mixed judgements_,
@sec-llbca-statements), its forgettability premises in the mixed forgettability
$tack.r_"ghost"$ of $Gamma$, and its lifetime premises in $Gamma$. The typing premises which
re-establish a conjunct of $#box[#raw("wf_value")]$ read at the polarity $plus.minus$ (the
contents which BC does not see, the content of a reserved loan whose reservation ends: in
#box[Subtype-CyclicMutableBorrow], #box[Subtype-ActivatedReservedBorrow],
#box[Subtype-ActivatedReservedBorrow-Right], #box[Subtype-ReservedLoan],
#box[Subtype-ActivatedReservedLoan], #box[Subtype-ActivatedReservedLoan-Right] and
#box[Subtype-Adt]) are read at $plus.minus Gamma$ too, and so are the premises which move a
type compared at $plus.minus Gamma$ by a link of @sec-llbca-environments, so that the link is
re-established: the promise premise of #box[Subtype-MutableBorrow] (compared with the future
type of the loan), the promise premise of #box[Subtype-ReservedLoan] (compared with the promise
of the reserved borrow) and the future-type premises of #box[Subtype-ReservedBorrow] and
#box[Subtype-CyclicReservedBorrow] (compared with the future type of the loan), as well as the
view premises of #box[Subtype-SharedBorrow] and #box[Subtype-DeadSharedBorrow] (RC-18: the
initial view of the borrow is compared with the new view at $plus.minus Gamma$ in
$#box[#raw("wf_value")]$). #box[Subtype-CyclicMutableBorrow] relates
the retained contents as well, so that the function pointers inside them are re-pinned with
their new views. A function-pointer value
is not compared with its old view: #box[Subtype-FnPtr] _re-pins_ it, checking its new view
against the signature of the function itself
($#ppin($cal(D)$, $Delta$, $Gamma$, $f$, $#ov($tau$)$, $tau'_"fn"$, $#lltrue$)$,
defined after $#box[#raw("wf_value")]$). The re-pin admits dead lifetimes ($#kw("allowDead") = #lltrue$)
uniformly: the ending rules (@sec-llbca-reorganizations) give values back in
$#lkill($Gamma$, $Alpha$)$ before the lifetimes $Alpha$ end, where the values still mention
lifetimes that are dead but not yet ended. In particular,
the first step of a sequence $#box[#raw("subtypedValSequence")]$ below, which gives back a value
at a loan's future type when an ending rule ends the loan, may reach a future type frozen before
the entry of a pointer call, whose link with the value is read at the polarity $plus.minus$
(_Well-formedness and ghost lifetimes_, before $#box[#raw("wf_value")]$).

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
      $cal(D), Delta, Gamma, emptyset tack.r_"ghost"^(plus.minus Gamma) tau_p >= tau'_p$,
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
      $cal(D), Delta, Gamma, emptyset tack.r_"ghost" tau_p >= tau'_p$,
      $cal(D), Delta, Gamma, emptyset tack.r_"ghost" tau_c <= tau'_c$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$)$,
        $#avdmb($beta^?$, $tau_(p,0)$, $tau'_p$, $tau_(c,0)$, $tau'_c$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-CyclicMutableBorrow],
      $Gamma tack.r alpha^? >= beta^?
        quad cal(D), Delta, Gamma, emptyset tack.r_"ghost" tau_p >= tau'_p
        quad cal(D), Delta, Gamma, emptyset tack.r_"ghost" tau_c <= tau'_c$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha_c$, $Lambda union {ell}$, $v_c$, $v'_c$)
        quad #phas_type_mixed($cal(D)$, $Delta$, $Gamma$, $emptyset$, $v'_c$, $tau'_c$, p: $plus.minus Gamma$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$,
        $#avcmb($ell$, $Alpha_c$, $beta^?$, $tau_(p,0)$, $tau'_p$, $tau_(c,0)$, $tau'_c$, $v'_c$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-SharedBorrow],
      $Gamma tack.r alpha^? >= beta^?
        quad cal(D), Delta, Gamma tack.r_"ghost"^(plus.minus Gamma) tau ssubtype tau'$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$,
        $#avsb($ell$, $alpha_0$, $tau_0$, $beta^?$, $tau'$)$)$,
    ) $),
    $ #nrule(
      name: [Subtype-DeadSharedBorrow],
      $Gamma tack.r alpha^? >= beta^?
        quad cal(D), Delta, Gamma tack.r_"ghost"^(plus.minus Gamma) tau ssubtype tau'$,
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
    $ #nrule(
      name: [Subtype-VirtualMutableLoan],
      $Gamma tack.r alpha <= beta$,
      $#pprefix($tau_s$, $tau'_s$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$, $v'$)$,
      $#psubtype_sequence($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau_f$, $tau'_s$)$,
      $cal(D), Delta, #lkill($Gamma$, $alpha_0$), Alpha tack.r_"ghost"^(plus.minus Gamma) #tobc($v'$) <= tau_f$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("true")$, $v'$, p: $plus.minus Gamma$)$,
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
      $#jsubmixed($cal(D)$, $Delta$, $Gamma$, $emptyset$, $tau'_f$, $tau_f$, p: $plus.minus Gamma$)$,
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
      $#jsubmixed($cal(D)$, $Delta$, $Gamma$, $emptyset$, $tau'_f$, $tau_f$, p: $plus.minus Gamma$)$,
      $#psubtype_sequence($cal(D)$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $beta_0$, $Alpha$)$,
        $tau_p$, $tau'_s$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$)$,
        $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta'^?$, $tau_(f,0)$, $tau'_f$, $tau_p$, $tau'_s$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Subtype-ActivatedReservedBorrow],
      $#jsubmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$,
        $#tresb($alpha'^?$, $tau'_p$, $beta'^?$, $tau'_f$)$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v_b$, $v'_b$)$,
      $#phas_type_mixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v'_b$,
        $#tmutb($beta'^?$, $tau'_f$, $tau'_p$)$, p: $plus.minus Gamma$)$,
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
      $#phas_type_mixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v$,
        $#tmutb($beta^?$, $tau_f$, $tau_p$)$, p: $plus.minus Gamma$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$,
        $#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Subtype-ReservedLoan],
      $Gamma tack.r alpha^? >= alpha'^? quad Gamma tack.r beta^? <= beta'^?$,
      $#jsubmixed($cal(D)$, $Delta$, $Gamma$, $emptyset$, $tau'_p$, $tau_p$, p: $plus.minus Gamma$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $alpha_0$, $Alpha$)$,
        $Lambda union {ell}$, $v_c$, $v'_c$)$,
      $#pprefix($tau_s$, $tau'_s$)
        quad #psubtype_sequence($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau_f$, $tau'_s$)$,
      $not #kw("res")' arrow.r.double
        ((Gamma tack.r #ldead($alpha'^?$)) and
          #jforgetv($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("true")$, $v'_c$, p: $plus.minus Gamma$))$,
      $not #kw("res")' arrow.r.double
        #phas_type_mixed($cal(D)$, $Delta$, $Gamma$, $emptyset$, $v'_c$, $tau'_p$, p: $plus.minus Gamma$)$,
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
      $#jsubmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$,
        $#tresl($alpha'^?$, $tau'_p$, $tau'_c$, $beta'^?$, $tau'_f$)$)$,
      $Gamma tack.r #ldead($alpha'^?$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v_l$, $v'_l$)$,
      $#phas_type_mixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v'_l$,
        $#tmutl($beta'^?$, $tau'_f$)$, p: $plus.minus Gamma$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$)$,
        $#avarl($alpha'^?$, $tau'_p$, $tau'_c$, $beta'^?$, $tau'_f$, $v'_l$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Subtype-ActivatedReservedLoan-Left],
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("false")$,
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
      $#phas_type_mixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v$,
        $#tmutl($beta^?$, $tau_f$)$, p: $plus.minus Gamma$)$,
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
      $tau'_"fn" = #tfnptr($n'$, $C'$, $#ov($tau'$)$, $tau'$)
        quad #ppin($cal(D)$, $Delta$, $Gamma$, $f$, $#ov($tau$)$, $tau'_"fn"$, $#lltrue$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avfnptr($f$, $#ov($tau$)$, $tau_"fn"$, $tau_("fn",0)$)$,
        $#avfnptr($f$, $#ov($tau$)$, $tau'_"fn"$, $tau_("fn",0)$)$)$,
    ) $),
    $ #nrule(
      name: [Subtype-Bot],
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$, $v'$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("false")$, $v'$, p: $plus.minus Gamma$)$,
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
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("false")$, $w$, p: $plus.minus Gamma$)$,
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
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("true")$, $v'$, p: $plus.minus Gamma$)$,
      $cal(D), Delta, #lkill($Gamma$, $alpha$), Alpha tack.r_"ghost"^(plus.minus Gamma) #tobc($v'$) <= tau_f$,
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
        quad (#kw("cons")' arrow.l.r.double #ov($alpha'^?_i$)^? = #pnone)$,
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $forall #ov($alpha^?$), #ov($alpha'^?_i$).
        thin #ov($alpha^?$)^? = #psome($#ov($alpha^?$)$) and
        #ov($alpha'^?_i$)^? = #psome($#ov($alpha'^?_i$)$)
        arrow.r.double #jsubmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$,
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
       quad #kw("let") thin sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha'^?_i,
         #dat($T_d$, "typeVars", $j$) |-> tau'_j} thin #kw("in") \
       quad forall k. quad
         #phas_type_mixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $upsilon'_k$,
           tsubst($sigma$, dconsfield($T_d$, $n$, $k$)), p: $plus.minus Gamma$))$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau_j$)$, $#ov($upsilon_k$)$),
        avadt($Tau$, $n$, $#kw("cons")'$, $#ov($alpha'^?_i$)^?$, $#ov($tau'_j$)$,
          $#ov($upsilon'_k$)$))$,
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
        quad #jsubmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau$, $tau'$)$,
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
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avvar($a$, $v$)$, p: $epsilon$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Literal],
      $$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avlit($(s, #kw("vis"))^?$, $v_"lit"$)$, p: $epsilon$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-DeadMutableBorrow],
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tmutb($beta^?$, $tau_p$, $tau_c$)$, p: $epsilon$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avdmb($beta^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$)$, p: $epsilon$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-MutableLoan],
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tmutl($beta$, $#platest($tau_f$, $tau_s$)$)$, p: $epsilon$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avml($#kw("vis")$, $ell$, $beta_0$, $beta$, $tau_f$, $tau_s$)$, p: $epsilon$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-CyclicMutableLoan],
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tmutl($beta^?$, $#platest($tau_f$, $tau_s$)$)$, p: $epsilon$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $beta^?$, $tau_f$, $tau_s$)$, p: $epsilon$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-CyclicMutableBorrow],
      $#jsubmixed($cal(D)$, $Delta$, $Gamma$, $emptyset$, $tau_c$, $tau_p$, p: $epsilon$)$,
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("true")$, $tau_c$, p: $epsilon$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$, p: $epsilon$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-VirtualMutableLoan],
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tmutl($beta$, $#platest($tau_f$, $tau_s$)$)$, p: $epsilon$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $v$, p: $epsilon$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avvml($beta_0$, $beta$, $v$, $tau_f$, $tau_s$)$, p: $epsilon$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-FakeMutableLoan],
      $#kw("inside") = #kw("true") or Gamma tack.r #ldead($beta^?$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $v$, p: $epsilon$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avfml($beta^?$, $v$)$, p: $epsilon$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-SharedLoan],
      $#kw("vis") = #lltrue arrow.r.double
        (#kw("inside") = #kw("true") or Gamma tack.r #ldead($beta^?$)
          or (exists gamma^? in Alpha, Gamma tack.r beta^? <= gamma^?))$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $v$, p: $epsilon$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avsl($#kw("vis")$, $ell$, $beta^?$, $v$)$, p: $epsilon$)$,
    ) $),
    $ #nrule(
      name: [Forgettable-SharedBorrow],
      $$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avsb($ell$, $beta_0$, $tau_0$, $beta^?$, $tau$)$, p: $epsilon$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-DeadSharedBorrow],
      $$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avdsb($beta^?$, $tau_0$, $tau$)$, p: $epsilon$)$,
    ) $,
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Forgettable-ReservedBorrow],
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tmutb($beta^?$, $tau_f$, $#platest($tau_p$, $tau_s$)$)$, p: $epsilon$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avrb($#kw("res")$, $ell$, $alpha_0$, $alpha$, $tau_p$, $tau_s$,
          $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$)$, p: $epsilon$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Forgettable-ActivatedReservedBorrow],
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$, p: $epsilon$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $v_b$, p: $epsilon$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)$, p: $epsilon$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Forgettable-CyclicReservedBorrow],
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tmutb($beta^?$, $tau_f$, $#platest($tau_p$, $tau_s$)$)$, p: $epsilon$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$)$, p: $epsilon$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Forgettable-ReservedLoan],
      $#phas_type_mixed($cal(D)$, $Delta$, $#lkill($Gamma$, $alpha^?$)$,
        $emptyset$, $v_c$, $tau_p$, g: $#lghosts($Gamma$)$, p: $epsilon$)
        quad #jforgetv($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("true")$, $v_c$, p: $epsilon$)$,
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$,
        $Alpha$, $#kw("inside")$,
        $#tmutl($beta^?$, $#platest($tau_f$, $tau_s$)$)$, p: $epsilon$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
          $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$, p: $epsilon$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Forgettable-ActivatedReservedLoan],
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$, p: $epsilon$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $v_l$, p: $epsilon$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$)$, p: $epsilon$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Forgettable-CyclicReservedLoan],
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tmutl($beta$, $#platest($tau_f$, $tau_s$)$)$, p: $epsilon$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$, p: $epsilon$)$,
    ) $),
    $ #nrule(
      name: [Forgettable-Box],
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("true")$, $v$, p: $epsilon$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $#avbox($v$)$, p: $epsilon$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Bottom],
      $$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avbot($v^?$, $tau$)$, p: $epsilon$)$,
    ) $,

    $ #nrule(
      name: [Forgettable-Tuple],
      $forall i. quad #jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $v_i$, p: $epsilon$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $(#ov($v_i$))$, p: $epsilon$)$,
    ) $,
    [],
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Forgettable-FnPtr],
      $$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avfnptr($f$, $#ov($tau$)$, $tau_"fn"$, $tau_("fn",0)$)$, p: $epsilon$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-MutableBorrow],
      $#jsubmixed($cal(D)$, $Delta$, $#lkill($Gamma$, $beta^?$)$, $emptyset$, $#tobc($v_c$)$, $tau_p$,
          g: $#lghosts($Gamma$)$, p: $epsilon$)
        quad #jforgetv($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("true")$, $v_c$, p: $epsilon$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avmb($ell$, $beta_0$, $beta^?$, $tau_(p,0)$, $tau_p$, $v_c$)$, p: $epsilon$)$,
    ) $),
    grid.cell(colspan: 2,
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
        #dfield($T_d$, "lifetimes").#kw("length") = #ov($alpha^?$).#kw("length") and
        #jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
          $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]$, p: $epsilon$)$,
      $forall k. quad #jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $upsilon_k$, p: $epsilon$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon_k$)$), p: $epsilon$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-IfThenElse],
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $v$, p: $epsilon$)$,
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $tau$, p: $epsilon$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$, p: $epsilon$)$,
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
      $#ov($tau$)$, $#ov($upsilon_i$)$)$)$], [$::=$],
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
        $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$)$)
          ::= #poverwritable($Omega$, $v_l$)$),
  grid.cell(colspan: 3,
    $#poverwritable($Omega$,
        $#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$)
          ::= #kw("false")$),
  [$#poverwritable($Omega$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$)$)$],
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
shared borrow with any optional current lifetime. `Copy-FnPtr` may change the
visible type of the copied function pointer to any function-pointer type at which the
pointer can be pinned ($#ppin($cal(D)$, $Delta$, $Gamma$, $f$, $#ov($tau$)$, $tau'_"fn"$, $#lltrue$)$,
defined after $#box[#raw("wf_value")]$; the copy keeps $tau_("fn",0)$):
BC may copy a function pointer through a shared borrow, in which case the copy has
the type given by the shared view, which is anchored on the pin.
As in shared subtyping (@sec-llbca-basic-defs), the premises comparing a pinned type
($tau_0$) to the new view are read in the mixed shared subtyping
$#jssubmixed($cal(D)$, $Delta$, $Gamma$, $tau$, $tau'$, p: $plus.minus Gamma$)$ (_Mixed judgements_,
@sec-llbca-statements), at the polarity $plus.minus Gamma$ (RC-18: the copy stores the new view
as its initial view, against which the shared value is read): their lifetime skeleton in
$Gamma$ and their function-pointer types in
the typing context $#lghost($Gamma$)$, while the lifetime premises and the validity premises are
read in $Gamma$. Inside a callee, an
argument coerced at the entry of a function-pointer call keeps its pins but has a view
mentioning the ghost lifetime $gamma$ of the call, which is live in $Gamma$. Under a
function-pointer type, the pinned type may only be below that view once $gamma$ has ended, so
reading these premises in $Gamma$ would prevent the callee from copying, or borrowing, a
function-pointer argument that BC copies or borrows at its view. Reading them in
$#lghost($Gamma$)$ alone would in turn lose the lifetime skeleton that a later shared read
composes with facts read in $Gamma$.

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
      $#jssubmixed($cal(D)$, $Delta$, $Gamma$, $tau_0$, $tau'$, p: $plus.minus Gamma$)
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
      name: [Copy-FnPtr],
      $tau'_"fn" = #tfnptr($n$, $C'$, $#ov($tau'$)$, $tau'$)
        quad #ppin($cal(D)$, $Delta$, $Gamma$, $f$, $#ov($tau$)$, $tau'_"fn"$, $#lltrue$)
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
          $#ov($tau$)$, $#ov($upsilon_k$)$))$,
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
        $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$)$)$,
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
      $#dfield($T_d$, "lifetimes").#kw("length") = #ov($alpha_i$).#kw("length")
        quad #dfield($T_d$, "typeVars").#kw("length") = #ov($tau_j$).#kw("length")$,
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
        $#dcons($Tau$, $n$) chevron.l #ov($alpha_i$), #ov($tau_j$) chevron.r (o p_1, ..., o p_m)$,
        avadt($Tau$, $n$, $#kw("true")$, $#pnone$, $#ov($tau_j$)$,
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

The premise $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v$, $tau_c$)$ of the
#box[Rv-SharedBorrow] rules is anchored on the pins of $v$: its premises comparing types are
read in the mixed shared subtyping (lifetime skeleton in $Gamma$, function-pointer types in the
typing context $#lghost($Gamma$)$), except that a function-pointer value is checked by the pin
of the new view (#box[SharedSubtype-FnPtr], at the polarity $plus.minus$), and its lifetime premises in
$Gamma$ (@sec-llbca-basic-defs), as for #box[Copy-SharedBorrow] and #box[Copy-FnPtr]. The other
premises of these rules, and the validity of $tau_c$ in particular, are read in $Gamma$.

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
        quad forall j, thin #pwellformed($cal(D)$, $Delta$, $tau_j$)$,
      $forall j, thin #dat($f_d$, "move", $j$) arrow.r.double
        #pmoveable($cal(D)$, $Delta$, $tau_j$)
        quad forall j, thin #dat($f_d$, "forget", $j$) arrow.r.double
        #jforgetbc($cal(D)$, $Delta$, $Gamma'$, $emptyset$, $#kw("false")$, $tau_j$)$,
      $forall j, thin #pcallable($cal(D)$, $Delta$, $Gamma$, $tau_j$)$,
      $#pcallable($cal(D)$, $Delta$, $Gamma$, $tau_"fn"$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $#efnptr($f$, $n$, $#ov($kappa_i$)$, $#ov($tau_j$)$)$,
        $#avfnptr($f$, $#ov($tau_j$)$, $tau_"fn"$, $tau_"fn"$)$, $Omega$)$,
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
      $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$)$)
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
  #pnolft($Gamma$, avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon_k$)$))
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
      name: [EndValue-DeadMutBorrow],
      $#jend($cal(D)$, $Gamma$, $tau_(p,0)$, $tau'_(p,0)$)
        quad #jend($cal(D)$, $Gamma$, $tau_p$, $tau'_p$)$,
      $#jend($cal(D)$, $Gamma$, $tau_(c,0)$, $tau'_(c,0)$)
        quad #jend($cal(D)$, $Gamma$, $tau_c$, $tau'_c$)$,
      $#jend($cal(D)$, $Gamma$,
        $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$)$,
        $#avdmb($alpha^?$, $tau'_(p,0)$, $tau'_p$, $tau'_(c,0)$, $tau'_c$)$)$,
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
      $forall j. quad #jend($cal(D)$, $Gamma$, $tau_j$, $rho_j$)$,
      $forall k. quad #jend($cal(D)$, $Gamma$, $upsilon_k$, $upsilon'_k$)$,
      $#jend($cal(D)$, $Gamma$, avadt($Tau$, $n$, $#llfalse$, $(#psome($#ov($alpha^?_i$)$))$, $#ov($tau_j$)$, $#ov($upsilon_k$)$),
        avadt($Tau$, $n$, $#llfalse$, $(#psome($#ov($alpha'^?_i$)$))$, $#ov($rho_j$)$,
          $#ov($upsilon'_k$)$))$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [EndValue-Cons],
      $#ov($tau_j$).#kw("length") = #ov($rho_j$).#kw("length")$,
      $forall j. quad #jcompat($cal(D)$, $tau_j$, $rho_j$)$,
      $forall k. quad #jend($cal(D)$, $Gamma$, $upsilon_k$, $upsilon'_k$)$,
      $#jend($cal(D)$, $Gamma$,
        avadt($Tau$, $n$, $#lltrue$, $#pnone$, $#ov($tau_j$)$, $#ov($upsilon_k$)$),
        avadt($Tau$, $n$, $#lltrue$, $#pnone$, $#ov($rho_j$)$, $#ov($upsilon'_k$)$))$,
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
layout arguments and ends only its actual fields. Because
$#pnolft($Gamma$, $v$)$ holds before the lifetime-ending judgement is applied,
the judgement does not remove any remaining value-level loan or borrow
constructor. We lift it pointwise to environments using the same notation;
every value premise retains the supplied target $Gamma$.

*Definition ($#box[#raw("endable_source")]$):* a BC type, located where the
enclosing shared loans are $Alpha$, is an *endable source* if it has an endable or
forgettable supertype (forgettable at $#kw("inside") = #kw("true")$, as in the premise of
`Subtype-MutableLoan-Right`). Like forgettability, it is a member of the mixed judgements
(_Mixed judgements_, @sec-llbca-statements): its supertype is read in the mixed subtyping
$tack.r_"ghost"$ of $Gamma$, at the polarity $plus.minus Gamma$, and its forgettable disjunct in
the mixed forgettability (at $circle.small$); only its endable disjunct, BC's judgement
$#box[#raw("endable")]$, is read in $Gamma$. The supertype is read at $plus.minus Gamma$ because
the give-back payloads of $#box[#raw("endable_dying")]$ (below) of the borrows of a value are
obtained by composing it with the BC facts of $#box[#raw("endable")]$:
$
  #pendablesource($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau$) ::= &
    exists tau'. thin #jsubmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau$, $tau'$, p: $plus.minus Gamma$)
    and (#pendable($cal(D)$, $#tobc($Delta$)$, $Gamma$, $tau'$) \
  & quad or #jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("true")$, $tau'$))
$

*Definition ($#box[#raw("endable_dying")]$):* every borrow that dies can give
back. Whether a borrow dies is decided by its concrete lifetimes only ($alpha_0$,
$beta_0$); the definition is used with $Gamma$ the killed context. These deadness guards and the
filters of enclosing shared loans are read in $Gamma$, while the subtyping payloads (the
conditions $... <= tau_p$ and $... <= tau_f$ under the guards), which relate views to promises
and future types, are read in the mixed subtyping $tack.r_"ghost"$ of $Gamma$, and the endable
sources and the forgettability of the content of a reserved loan are members of the mixed
judgements as well (_Mixed judgements_, @sec-llbca-statements). The subtyping payloads are the
first step of the give-back of the dying borrow (the content of a mutable borrow or of a reserved
loan against its promise, the latest view of a reserved or cyclic reserved borrow against its
future type): like the links (_Well-formedness and ghost lifetimes_, before
$#box[#raw("wf_value")]$), they are read at the polarity $plus.minus Gamma$, protected in the
killed context $Gamma$ in which they are read, which is the context of the environment after
#box[Reorg-EndLifetimes], and so is the forgettability of the content of a reserved loan
(RC-16a: the borrows it holds are given back in turn). For a borrow which BC
sees, a payload is BC's own premise of $#box[#raw("endable")]$ on the BC view
$#tobc($Omega$)$ (for instance $#tobc($v_c$) <= tau_p$ for a mutable borrow), a BC derivation
on BC types; for a borrow inside a content which BC does not see, it is BC's premise on the
type standing for that content composed with the typing of the content against that type, read at
$plus.minus$ in $#box[#raw("wf_value")]$ for this reason. As in the
well-formedness of values ($#box[#raw("wf_value")]$), $Alpha$ is the set of enclosing shared loans. BC types are never entered.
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
      #jsubmixed($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#tobc($v_c$)$, $tau_p$, p: $plus.minus Gamma$)) \
  & quad quad and #pendabledying($cal(D)$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $alpha_0$, $Alpha$)$, $v_c$) \
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$)$)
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
      #jsubmixed($cal(D)$, $Delta$, $Gamma$, $emptyset$,
        $#platest($tau_p$, $tau_s$)$, $tau_f$, p: $plus.minus Gamma$)) \
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)$)
    ::= #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v_b$) \
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$)$) \
  & quad ::= (Gamma tack.r #ldead($beta_0$)) arrow.r.double
      (#jsubmixed($cal(D)$, $Delta$, $Gamma$, $emptyset$,
        $#platest($tau_p$, $tau_s$)$, $tau_f$, p: $plus.minus Gamma$) \
  & quad quad and #pendablesource($cal(D)$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $beta_0$, $Alpha$)$,
        $#platest($tau_p$, $tau_s$)$)) \
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$,
      $#avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
        $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$) \
  & quad ::= ((#kw("res") and Gamma tack.r #ldead($alpha_0$)) arrow.r.double
      (#jsubmixed($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#tobc($v_c$)$, $tau_p$, p: $plus.minus Gamma$) \
  & quad quad quad and #jforgetv($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("true")$, $v_c$, p: $plus.minus Gamma$))) \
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
  & #pendabledying($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon_k$)$)$) \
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

`Reorg-FreshGhost` introduces a fresh lifetime, as `Reorg-FreshLifetime`, and also makes it a
ghost ($#laddghost($Gamma$, $alpha$)$, see _Lifetime contexts and ghost lifetimes_,
@sec-llbca-statements). In practice,
it introduces the lifetime $gamma$ of a function-pointer call, which `Reorg-AddConstraint`
then places below the live lifetimes (#box[Eval-CallPtr-Body-Return]). A ghost leaves the
ghosts when it ends: in `Reorg-EndLifetimes`, $Gamma' = #lkill($Gamma$, $Alpha$)$ removes the
lifetimes of $Alpha$ from the ghosts. `Reorg-CollapseLifetimes` and `Reorg-SubstLifetimes`
map the ghosts with $sigma$.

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
$sigma(Gamma)$ maps $sigma$ over the live and frozen lifetime sets, over
both endpoints of every constraint and over the ghosts
($#lghosts($sigma(Gamma)$) = sigma(#lghosts($Gamma$))$, see _Lifetime contexts and ghost
lifetimes_, @sec-llbca-statements). The notation $sigma(v)$ recursively maps
every lifetime stored directly in an #llbca value and every free lifetime of its
embedded BC types (bound lifetimes are left unchanged). The notation $sigma(Omega)$ applies this operation to every bound value,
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
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Reorg-Equiv],
      $#jlftctxle($Gamma$, $Gamma'$) quad #jlftctxle($Gamma'$, $Gamma$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega$)$,
    ) $),
    $ #nrule(
      name: [Reorg-FreshLifetime],
      $#palpha_not_in($alpha$, $Gamma$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma union {alpha}$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-FreshGhost],
      $#palpha_not_in($alpha$, $Gamma$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $#laddghost($Gamma$, $alpha$)$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-AddConstraint],
      $Gamma tack.r alpha quad Gamma tack.r beta$,
      $forall gamma thin gamma' in Gamma.#kw("frozen"), thin
        #jlftle($Gamma union {alpha <= beta}$, $gamma$, $gamma'$) arrow.r.double #jlftle($Gamma$, $gamma$, $gamma'$)$,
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
      $#pendabledyingenv($cal(D)$, $Delta$, $#lkill($Gamma$, $Alpha$)$, $Omega$)$,
      $Gamma' = #lkill($Gamma$, $Alpha$)$,
      $#jreorgend($cal(D)$, $Delta$, $#lkill($Gamma$, $Alpha$)$, $Omega$, $Omega_e$)$,
      $#pnolft($#lkill($Gamma$, $Alpha$)$, $Omega_e$)
        quad #pclosedcycles($Omega_e$)
        quad #jend($cal(D)$, $#lkill($Gamma$, $Alpha$)$, $Omega_e$, $Omega'$)$,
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
          $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$)$)$,
      $#jwrite($Omega$, $pi$,
        $#avdmb($emptyset$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$)$, $Omega'$)$,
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
          $#avdmb($emptyset$, $tau_(p,0)$, $tau_p$, $#psharedcore($v_c$)$, $#tobc($v_c$)$)$,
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
          $#avdmb($emptyset$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$)$,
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
        $#avdmb($emptyset$, $tau_(b,0)$, $tau_b$, $tau_p$, $#platest($tau_p$, $tau'_s$)$)$, $v'_c$)$,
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
        $#prawcyclicrepr($cal(D)$,
          $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$)$,
          $#avdmb($alpha^?$, $tau_(p,0)$, $tau'_p$, $tau_(c,0)$, $tau'_c$)$)$,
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
          $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$,
          $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau'_p$, $tau_(c,0)$, $tau'_c$, $v'_c$)$)$,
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
        $#prawcyclicrepr($cal(D)$,
          $#avdsb($alpha^?$, $tau_0$, $tau$)$,
          $#avdsb($alpha^?$, $tau_0$, $tau'$)$)$,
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
        $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
          quad forall j.
            #jcompat($cal(D)$, $tau_j$, $tau'_j$)
          quad #prawcyclicrepr($cal(D)$, $#ov($upsilon$)$, $#ov($upsilon'$)$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$,
            $#ov($tau_j$)$, $#ov($upsilon$)$)$,
          $#avadt($Tau$, $n$, $#kw("cons")'$, $#ov($alpha'^?$)^?$,
            $#ov($tau'_j$)$, $#ov($upsilon'$)$)$)$,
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
  & #pexpand($s$, $b$, $#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$)$) ::= \
  & quad #avdmb($alpha^?$, $#pexpand($s$, $b$, $tau_(p,0)$)$, $#pexpand($s$, $b$, $tau_p$)$,
    $#pexpand($s$, $b$, $tau_(c,0)$)$, $#pexpand($s$, $b$, $tau_c$)$) \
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

*Lifetime contexts and ghost lifetimes.* <sec-llbca-lifetime-contexts>
An #llbca lifetime context $Gamma$ is a BC lifetime context together with a
finite set $#lghosts($Gamma$) subset.eq Gamma.#kw("live")$ of live _ghost_ lifetimes;
a BC lifetime context is read as the #llbca lifetime context with no ghosts. We
also write $Gamma$ for its underlying BC lifetime context: $Gamma$ is well-formed
when the latter is, and liveness, deadness, validity, freshness, the orderings
$Gamma tack.r alpha^? <= beta^?$ and the BC judgements are read in it. The
_typing context_ of $Gamma$ is the BC lifetime context
$
  #lghost($Gamma$) ::= #lkill($Gamma$, $#lghosts($Gamma$)$)
$
in which the ghosts are ended. Unless stated otherwise, the judgements of this
document are read in $Gamma$; the comparisons between types are read in the mixed judgements
of $Gamma$ (_Mixed judgements_ below), whose function-pointer comparisons are read in
$#lghost($Gamma$)$.

The BC operations on lifetime contexts (freezing, adding a live lifetime or a
constraint, adding a lifetime below every live lifetime, killing, extending with the opened
binders and constraints of a function-pointer type, lifetime
substitution) are lifted to #llbca lifetime contexts: they act on the
underlying BC context and keep the ghosts, except that killing and extending remove the
lifetimes they end from the ghosts (so that the ghosts stay live) and that a
lifetime substitution $sigma$ maps them:
$
  #lghosts($(#lkill($Gamma$, $Alpha$))$) &::= #lghosts($Gamma$) inter (#lkill($Gamma$, $Alpha$)).#kw("live") \
  #lghosts($(#lextend($Gamma$, $#ov($beta$)$, $C$))$) &::= #lghosts($Gamma$) inter (#lextend($Gamma$, $#ov($beta$)$, $C$)).#kw("live") \
  #lghosts($sigma(Gamma)$) &::= sigma(#lghosts($Gamma$))
$
A fresh ghost is added with $#laddghost($Gamma$, $alpha$)$, which is $Gamma union {alpha}$
with $#lghosts($#laddghost($Gamma$, $alpha$)$) ::= #lghosts($Gamma$) union {alpha}$
(#box[Reorg-FreshGhost]).
An #llbca lifetime context also carries a finite set $#lanchors($Gamma$)$ of _anchors_, pairs
$(g, r)$ of frozen lifetimes, $g, r in Gamma.#kw("frozen")$ (RC-11, RC-22): $r$ is an anchor
_for_ the ghost $g$. The anchors are the only lifetimes that may protect a function-pointer comparison
which holds once some ghosts are ended (#box[Safe-Anchor] and #box[Safe-Dead], _Protected output
lifetimes_ below), and an anchor for $g$ is one that no step can place below $g$ while it is
an anchor for $g$: it stays frozen as long as $g$ is a ghost. The anchors are indexed by the
ghosts (RC-22) because the ghosts of nested function-pointer calls do not have the same stable
lifetimes: the lifetimes frozen by the entry of the innermost call are stable for its own ghost
only (_Function calls_ below). A BC lifetime context, which has no ghost, is read with
$#lanchors($Gamma$) = emptyset$. The lifted operations keep the anchors, except that killing
and extending keep only the anchors that stay frozen, like the ghosts,
$
  #lanchors($(#lkill($Gamma$, $Alpha$))$) &::= {(g, r) in #lanchors($Gamma$) | g, r in (#lkill($Gamma$, $Alpha$)).#kw("frozen")} \
  #lanchors($(#lextend($Gamma$, $#ov($beta$)$, $C$))$) &::= {(g, r) in #lanchors($Gamma$) | g, r in (#lextend($Gamma$, $#ov($beta$)$, $C$)).#kw("frozen")} \
  #lanchors($sigma(Gamma)$) &::= {(sigma(g), sigma(r)) | (g, r) in #lanchors($Gamma$)}
$
(a lifetime substitution $sigma$ maps them), and that the two freezing operations of the calls
set them: $#lfreezeall($Gamma$)$ keeps only the anchors frozen in $Gamma$ (RC-11), and
$#lfreezeptr($Gamma$)$, the body context of a function-pointer call, adds every lifetime
live in $Gamma$ as an anchor for the ghost of the call, the only ghost not frozen in $Gamma$
(RC-11b, RC-22; _Function calls_ below).
Accordingly, $#jlftctxle($Gamma$, $Gamma'$)$ holds when it holds for the
underlying BC contexts, $#lghosts($Gamma$) = #lghosts($Gamma'$)$ and
$#lanchors($Gamma$) = #lanchors($Gamma'$)$.

*Mixed judgements.* <sec-llbca-mixed>
Every comparison between types in the rules of #llbca and in its invariant is read in the
_mixed judgements_ of an #llbca lifetime context $Gamma$. For a set $G$ of lifetimes (in
practice $G subset.eq #lghosts($Gamma$)$), the mixed subtyping
$#jsubmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau$, $tau'$, g: $G$)$, the mixed
forgettability $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $tau$, g: $G$)$
of BC types and the mixed shared subtyping
$#jssubmixed($cal(D)$, $Delta$, $Gamma$, $tau$, $tau'$, g: $G$)$ are defined by the rules of BC's
subtyping, forgettability and shared subtyping (BC reference, _Subtyping_), with the same premises
in the same order (@fig-llbca-mixed-sub, @fig-llbca-mixed-forget and @fig-llbca-mixed-ssub); as
in BC, the mixed subtyping and the mixed forgettability are mutually recursive:
- the lifetime premises (orderings, deadness, the filters
  $#plftfilter($Gamma$, $alpha^?$, $Alpha$)$, the lifetime comparisons
  $#vlftcomp($Gamma$, $#kw("variance")$, $alpha^?$, $beta^?$)$ of the ADT rules, and in
  forgettability the conditions $#kw("inside") = #kw("true") or Gamma tack.r #ldead($beta^?$)$,
  the subsumption $exists gamma^? in Alpha, Gamma tack.r beta^? <= gamma^?$ and
  $#padtlftforgettable($cal(D)$, $Gamma$, $Tau$, $#ov($alpha^?$)$)$) are read in $Gamma$ (in its
  underlying BC context);
- every premise comparing types is read in the mixed subtyping or shared subtyping at the same
  $G$ (in #box[SubtypeMixed-MutableLoan-Right], #box[SharedSubtypeMixed-MutableLoan-Right] and in
  the give-back of #box[ForgettableMixed-MutableBorrow], in the lifted
  $#lkill($Gamma$, $alpha^?$)$ or $#lkill($Gamma$, $beta^?$)$, which keeps the live ghosts), and
  every forgettability premise (of #box[SubtypeMixed-Bot], #box[SubtypeMixed-MutableLoan-Right],
  #box[SubtypeMixed-ReservedLoan-Activate] and of the mixed forgettability rules themselves) in
  the mixed forgettability at the same $G$;
- except in the rules for function pointers at the polarity $circle.small$ (below),
  #box[SubtypeMixed-FnPtr] and #box[SharedSubtypeMixed-FnPtr], which read the whole BC instance (#box[Subtype-FnPtr],
  #box[SharedSubtype-FnPtr]) in $#lkill($Gamma$, $G$)$, in which the lifetimes of $G$, and the
  lifetimes below them, have ended (#box[ForgettableMixed-FnPtr] has no premise, as in BC).
The variance-indexed comparisons of the ADT rules are, at every polarity $epsilon$ (below),
$
  #vsubmixed($cal(D)$, $Delta$, $Gamma$, $#vcovar$, $tau$, $tau'$, g: $G$, p: $epsilon$)
    &::= #jsubmixed($cal(D)$, $Delta$, $Gamma$, $emptyset$, $tau$, $tau'$, g: $G$, p: $epsilon$) \
  #vsubmixed($cal(D)$, $Delta$, $Gamma$, $#vcontra$, $tau$, $tau'$, g: $G$, p: $epsilon$)
    &::= #jsubmixed($cal(D)$, $Delta$, $Gamma$, $emptyset$, $tau'$, $tau$, g: $G$, p: $epsilon$) \
  #vsubmixed($cal(D)$, $Delta$, $Gamma$, $#vinv$, $tau$, $tau'$, g: $G$, p: $epsilon$)
    &::= #jsubmixed($cal(D)$, $Delta$, $Gamma$, $emptyset$, $tau$, $tau'$, g: $G$, p: $epsilon$)
      and #jsubmixed($cal(D)$, $Delta$, $Gamma$, $emptyset$, $tau'$, $tau$, g: $G$, p: $epsilon$) \
  #vssubmixed($cal(D)$, $Delta$, $Gamma$, $#vcovar$, $tau$, $tau'$, g: $G$, p: $epsilon$)
    &::= #jssubmixed($cal(D)$, $Delta$, $Gamma$, $tau$, $tau'$, g: $G$, p: $epsilon$) \
  #vssubmixed($cal(D)$, $Delta$, $Gamma$, $#vcontra$, $tau$, $tau'$, g: $G$, p: $epsilon$)
    &::= #jssubmixed($cal(D)$, $Delta$, $Gamma$, $tau'$, $tau$, g: $G$, p: $epsilon$) \
  #vssubmixed($cal(D)$, $Delta$, $Gamma$, $#vinv$, $tau$, $tau'$, g: $G$, p: $epsilon$)
    &::= #jssubmixed($cal(D)$, $Delta$, $Gamma$, $tau$, $tau'$, g: $G$, p: $epsilon$)
      and #jssubmixed($cal(D)$, $Delta$, $Gamma$, $tau'$, $tau$, g: $G$, p: $epsilon$)
$
*Polarity.* The mixed judgements carry, next to $G$, a _polarity_
$epsilon ::= circle.small | +Gamma_b | plus.minus Gamma_b | -Gamma_b$, where $Gamma_b$ (an #llbca
lifetime context) is the _protection context_:
$#jsubmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau$, $tau'$, g: $G$, p: $epsilon$)$,
$#jssubmixed($cal(D)$, $Delta$, $Gamma$, $tau$, $tau'$, g: $G$, p: $epsilon$)$ and
$#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $tau$, g: $G$, p: $epsilon$)$,
and hence the mixed typing of values, the value-level judgements,
$#box[#raw("subtypedValSequence")]$, $#box[#raw("endable_source")]$ and
$#box[#raw("endable_dying")]$. The polarity $circle.small$ is the reading described above (the
whole function-pointer comparison in $#lkill($Gamma$, $G$)$, #box[SubtypeMixed-FnPtr] and
#box[SharedSubtypeMixed-FnPtr]) and is not written: $tack.r_G$ stands for
$tack.r_G^circle.small$. The polarity $+Gamma_b$ is the reading of the outputs of the
function-pointer comparisons (#box[SubtypeMixed-FnPtr-Pos]), $plus.minus Gamma_b$ the reading of
the pins of function pointers
($#ppin($cal(D)$, $Delta$, $Gamma$, $f$, $#ov($tau_j$)$, $tau$, $#kw("allowDead")$)$,
defined after $#box[#raw("wf_value")]$, RC-19) and of the links between a value given back and a
future type (_Well-formedness and ghost lifetimes_, before $#box[#raw("wf_value")]$), including
the comparisons which are the first step of a give-back (the content of a reserved loan against
its promise, the promise of a reserved loan against that of its reserved borrow, the content of
a cyclic reserved loan against the promise of its cyclic reserved borrow, and
the give-back payloads of $#box[#raw("endable_dying")]$, and the typings of the contents which BC
does not see and the supertype of an endable source, through which these payloads are
obtained), and $-Gamma_b$ the reading of the negative leaves.
The protection context is never an opened context: every top-level use of $+Gamma_b$ or
$plus.minus Gamma_b$ (a pin, a link, a re-pin) starts with the context $Gamma$ of the judgement as
$Gamma_b$, and the rules for function pointers pass this inherited $Gamma_b$ down unchanged. This
also holds for the links read in a killed context: the payload of a virtual mutable loan
(in $#box[#raw("wf_value")]$, #box[Subtype-VirtualMutableLoan] and
#box[Subtype-VirtualMutableLoan-Right]) is read in $#lkill($Gamma$, $alpha_0$)$ but protected in
$Gamma$, at the polarity $plus.minus Gamma$; likewise the pins of a shared view read in
$#lkill($Gamma$, $alpha^?$)$ by #box[SharedSubtype-MutableLoan-Right] are protected in the
protection context of the enclosing view ($Gamma$ at the top level). Protecting them in
$#lkill($Gamma$, $alpha_0$)$ would not be stable: BC may later add a constraint $r <= alpha_0$ for a frozen lifetime $r$
(_Reorg-AddConstraint_ only forbids ordering two frozen lifetimes, and $alpha_0$ need not be
frozen), which ends the anchor $r$ of #box[Safe-Anchor] in $#lkill($Gamma'$, $alpha_0$)$. In
$Gamma$, a frozen lifetime is never ended (_Reorg-EndLifetimes_ requires
$#pendablelifetimectx($Gamma$, $A$)$, which forbids ending a set $A$ whose killing ends a
frozen lifetime), so an anchor of $Gamma$ stays live. An anchor $r$ may be dead in the reading
context $#lkill($Gamma$, $alpha_0$)$, when $Gamma tack.r r <= alpha_0$: the output occurrences
above it are then safe by #box[Safe-Dead] with the path of length zero
$#ppath($K$, $r$, $r$)$ ($d = r$). This is sound: the payload is compared against the future
type $tau_f$ only for the reading after the end of $alpha_0$, and $alpha_0$ never ends while
$r <= alpha_0$ holds: ending $alpha_0$ (with any set $A$ containing it) kills the lifetimes
below $alpha_0$, among which the frozen $r$, which
$#pendablelifetimectx($Gamma$, $A$)$ forbids; the constraint $r <= alpha_0$ is removed only
when $r$ or $alpha_0$ ends, and $r$ stays frozen and live. The give-back payloads of
$#box[#raw("endable_dying")]$ are not an exception: #box[Reorg-EndLifetimes] checks them in
$#lkill($Gamma$, $Alpha$)$, which is the lifetime context $Gamma'$ after the rule, so their
protection context is the context of the judgement in which the value given back is read. When
the protection context is irrelevant, we speak of the polarities $+$ and $plus.minus$. Every
rule other than the rules for function pointers passes $epsilon$ unchanged to all its type
premises (the variance flips of the ADT rules, the give-backs, #box[SubtypeMixed-MutableLoan-Right]
and the forgettability premises included), and its lifetime premises (orderings, deadness,
filters, forgettability conditions) are read in $Gamma$ at every $epsilon$, as above; in the
figures below, the polarity of these rules is not written, except in the premise of
#box[SubtypeMixed-Adt] which, at $epsilon != circle.small$, also compares in $Gamma$ (BC's
judgement) the type arguments at the guarded positions of the declaration (RC-15,
_Definition (guarded type parameters)_ below), so that the comparison of the arguments yields
that of the instantiated fields, in that of #box[SharedSubtypeMixed-Adt] which likewise compares
them in $Gamma$ by BC's shared subtyping (RC-18b), and in that of #box[ForgettableMixed-Adt] which, at
$epsilon != circle.small$, also asks the forget-marked arguments at the guarded positions to be
forgettable in $Gamma$ (BC's forgettability, RC-16), so that the forgettability of the arguments
yields that of the instantiated fields. #box[ForgettableMixed-FnPtr] keeps
no premise. With the polarity $+Gamma_b$, the rules for
function pointers instead compare parameters at $-Gamma_b$ and outputs at $+Gamma_b$ in $Gamma$ extended by
the opened binders (#box[SubtypeMixed-FnPtr-Pos]; as in BC's _Subtype-FnPtr_, the mechanization
additionally requires the opened constraints to be closed, see the convention on bound lifetimes
in the BC grammar; the opened lifetimes $#ov($beta$)$ are also fresh for $G$, so that the leaves
read in $#lkill($Gamma'$, $G$)$ do not end them, which makes (P-kill) below hold, and fresh for
the lifetimes of $Gamma_b$, so that renaming them never moves the protection context); at $-Gamma_b$ the whole BC instance is read
either in $#lkill($Gamma$, $G'$)$ for a subset $G' subset.eq G$, under the protection against $G'$ of the output occurrences of the right-hand side
($#box[#raw("protected")]$, below; #box[SubtypeMixed-FnPtr-Neg-Kill]: the future argument is
re-instantiated), or in $Gamma$ (#box[SubtypeMixed-FnPtr-Neg-Local]). #box[SubtypeMixed-FnPtr-Pos]
reads its parameters in $Gamma'$, which opens the constraints $C'$ of the right-hand side, but
passes the inherited protection context $Gamma_b$ (neither $Gamma'$ nor its own context
$Gamma$, which may itself be opened by an enclosing function-pointer type): a leaf below a
parameter is read in $#lkill($Gamma'$, $G$)$ (or in $Gamma'$) and protected in
$#lkill($Gamma_b$, $G$)$, and the opened binders $#ov($beta$)$, which are not in $Gamma_b$, never
need protection. Protecting in an opened context would not be stable under the constraints added
later in the current frame: the where-clauses of an enclosing function-pointer type can chain a
protected lifetime $r$ to a lifetime $y$ that is not frozen through its bound lifetimes
($r <= beta$ and $beta <= y$ in $C'$), and a later constraint $y <= g$ towards a ghost $g$ would
then end $r$ in the opened context. Such a chain makes the pointer uncallable: discharging $C'$
at a call requires $r <= y$, and $y <= g$ would then order the frozen lifetimes $r$ and $g$
($g$ is frozen, _Frozen ghosts_), which BC forbids (_Reorg-AddConstraint_, _Eval-Loop_); so the
leaves below its parameters are never exercised. With the polarity $plus.minus Gamma_b$,
read in the links between a value given back and a future type, a function-pointer
comparison outside function-pointer types is read either as with $+$ or, by
#box[SubtypeMixed-FnPtr-Link], as at $-Gamma_b$: the pointer given back there is re-instantiated.
A function-pointer value carries its comparisons with the signature only in its pins, which
are read at $plus.minus Gamma_b$ (RC-19) and are re-instantiable
($#box[#raw("pin")]$, defined after $#box[#raw("wf_value")]$).

A _negative leaf_ is a function-pointer comparison derived at a polarity $-Gamma_b$. The
polarity becomes negative exactly at the parameters of #box[SubtypeMixed-FnPtr-Pos] (or at
#box[SubtypeMixed-FnPtr-Link]) and stays negative below them, at any depth (under references,
mutable borrows, boxes, ADTs and further function pointers, whose whole comparison is then the
leaf). Below a mutable borrow, the invariant rules derive both directions at $-Gamma_b$: each
direction is a separate negative leaf, protected on its own right-hand side, so the outputs of
both sides are protected. A negative leaf is derived either by #box[SubtypeMixed-FnPtr-Neg-Kill],
the reading of the sides frozen before an entry (the arguments retyped by the entry, the future
types frozen before it), or by #box[SubtypeMixed-FnPtr-Neg-Local], the reading of the leaves of
the types produced in the current frame. #box[SubtypeMixed-FnPtr-Neg-Kill] asks that every
output occurrence of the right-hand side, free or bound, be safe (_Protected output lifetimes_
below): anchored below by a lifetime of the protection context that is an anchor for every
ghost the leaf reads as ended (_Lifetime contexts and ghost lifetimes_ above) and is live once
they are ended; or such that the where-clauses place such an anchor below a lifetime dead in
the opened context (the function pointer can then not be called); or, for the binders of the
right-hand side itself at non-contravariant positions, bounded above by safe occurrences only.
The leaf reads its comparison in $#lkill($Gamma$, $G'$)$ for a subset $G' subset.eq G$ of the
ghosts, the ones it needs ended (RC-22), and is protected against these ghosts only. The
anchors are frozen in $Gamma_b$, so that no later constraint added in the current frame can
place them below a ghost (the ghosts are frozen too, and $Gamma_b$, never an opened context,
has no bound lifetime through which such a constraint could be relayed), and an anchor for $g$
stays frozen as long as $g$ is a ghost (RC-11, RC-11b, RC-22: a call returns to its caller only
the caller's anchors for the caller's ghosts). A leaf of a link under
#box[SubtypeMixed-FnPtr-Link], or below a parameter of #box[SubtypeMixed-FnPtr-Pos], derived by
#box[SubtypeMixed-FnPtr-Neg-Kill] is subject to the same premise. This rule (and
#box[SharedSubtypeMixed-FnPtr-Neg-Kill]) also asks that the right-hand side be a pure type
(_Definition (pure types)_, below), in which $#box[#raw("protected")]$ sees every output
occurrence: otherwise #box[SubtypeMixed-Trans] would bypass the protection of
$A = #kw("fn") (#tshrb($rho'$, $#tu32$)) arrow.r #tshrb($rho$, $#tu32$)$ ($rho <= g in G$) through the
protected twin $#kw("fn") (#tshrb($rho'$, $#tu32$)) arrow.r #tmutl($emptyset$, $#tshrb($rho$, $#tu32$)$)$.
No value records which of the
two rules derives a leaf: the invariant only asks that each leaf have a derivation by one of them. All the lifetime
premises outside negative leaves are read in $Gamma$ at every polarity; a lifetime that is dead
at an input position of a pin's target is handled by the instantiation of the pin
($kappa^?_i := emptyset$, or an occurrence of $x$ re-instantiated by $emptyset$), and at a link position by
#box[SubtypeMixed-FnPtr-Link].

*Definition (pure types):* A BC type is _pure_ when it contains no $bot$, loan, reserved
borrow or loan, symbolic value or conditional type, at any depth (inside nested function-pointer
types too), except in the type arguments of a constructor value, which are only compared by
$#jcompat($cal(D)$, $tau$, $tau'$)$. Below, $kappa^?$ is an optional lifetime, free, bound or
$emptyset$:
#[
  #show math.equation: set block(breakable: true)
$
&#ppuretype($tau_"lit"$) = #kw("true") \
&#ppuretype($a$) = #kw("true") \
&#ppuretype($(#ov($tau_i$))$) = forall i. #ppuretype($tau_i$) \
&#ppuretype($#tmutb($kappa^?$, $tau_p$, $tau_c$)$) = #ppuretype($tau_p$) and #ppuretype($tau_c$) \
&#ppuretype($#tshrb($kappa^?$, $tau$)$) = #ppuretype($tau$) \
&#ppuretype($#tbox($tau$)$) = #ppuretype($tau$) \
&#ppuretype($#tadt[$Tau$][$#ov($kappa^?$)$][$#ov($tau_j$)$]$) = forall j. #ppuretype($tau_j$) \
&#ppuretype($#tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_k$)$)$) = forall k. #ppuretype($upsilon_k$) \
&#ppuretype($#tfnptr($n$, $C$, $#ov($tau_k$)$, $tau$)$) = (forall k. #ppuretype($tau_k$)) and #ppuretype($tau$) \
&#ppuretype($tau$) = #kw("false") quad #kw("otherwise")
$
]

*Definition (guarded type parameters):* At the polarities other than $circle.small$,
#box[SubtypeMixed-Adt] compares the type arguments of an ADT at the polarity of the rule, but
its declaration may place a type parameter below a function-pointer type, where the instantiated
fields are compared by #box[SubtypeMixed-FnPtr-Pos] and negative leaves: the comparison of the
argument at $epsilon$ does not give that of the instantiated fields (with a field
$#kw("fn") (#kw("fn") (X) arrow.r ()) arrow.r ()$, an argument comparison $tau <= tau'$ related
only in $#lkill($Gamma$, $G$)$ gives the negative leaf
$#kw("fn") (tau') arrow.r () <= #kw("fn") (tau) arrow.r ()$, which holds neither in $Gamma$ nor,
when the occurrences of $tau$ at negative positions are not safe, by protection). The
type arguments at such _guarded_ positions are therefore also compared in $Gamma$ (BC's
judgement, as a leaf read by #box[SubtypeMixed-FnPtr-Neg-Local]), RC-15. The judgement
$#ptyguarded($cal(D)$, $b$, $tau$, $a$)$ (@fig-llbca-tyguarded) states that the type variable $a$
occurs in the declared type $tau$ below a function-pointer type or in a _give-back position_ (the
promise or the current type of a mutable borrow, the promise or the future of a reserved borrow,
the promise or the current type of a reserved loan, when these two endpoints differ), directly or
in a type argument that the declaration of an ADT places at such a position; $b$ records that the
position is already one. The guarded positions serve #box[SubtypeMixed-Adt], which compares
their arguments in $Gamma$ (RC-15), #box[SharedSubtypeMixed-Adt], which compares them in $Gamma$
by BC's shared subtyping (RC-18b), and #box[ForgettableMixed-Adt], which asks their forget-marked
arguments to be forgettable in $Gamma$ (RC-16): each guarded position tightens the three rules at
$epsilon != circle.small$. The give-back positions are guarded (RC-17) because the forgettability
of a declared borrow compares its current type with its promise by an arbitrary derivation of the
declaration, which (P-fields-forget) below instantiates by BC in $Gamma$ at $epsilon != circle.small$.
When the two endpoints are equal, the instantiated give-back is derived by #box[SubtypeMixed-Refl]
at $epsilon$ instead and the borrowed type is not _made_ a guarded position: it is read at the flag
of the enclosing position (#box[GuardedTyVar-MutableBorrow-Refl],
#box[GuardedTyVar-ReservedBorrow-Refl], #box[GuardedTyVar-ReservedLoan-Refl], RC-17b): a field $r : #tmutb($alpha$, $X$, $X$)$ does not
guard $X$, so that two instantiations of its ADT are still compared at $epsilon$ only, e.g. at
the entry of a call through a function pointer. The $j$-th type parameter of a declaration $T_d$ is guarded when it occurs so in a field of
one of its constructors:
$
  #ptyparamguarded($cal(D)$, $T_d$, $j$) ::= exists C in T_d.#kw("constructors"), phi in C.#kw("fields").
    thin #ptyguarded($cal(D)$, $#llfalse$, $phi$, $#dat($T_d$, "typeVars", $j$).#kw("name")$)
$
Every position at which the instantiation of a declared type substitutes its type parameters
is read, the type arguments of a constructor value and the contents of a bottom or of a
conditional type included, so that below a function-pointer type or a give-back position every
occurring type variable is guarded.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [GuardedTyVar-Var],
      $$,
      $#ptyguarded($cal(D)$, $#lltrue$, $a$, $a$)$,
    ) $,
    $ #nrule(
      name: [GuardedTyVar-Box],
      $#ptyguarded($cal(D)$, $b$, $tau$, $a$)$,
      $#ptyguarded($cal(D)$, $b$, $#tbox($tau$)$, $a$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [GuardedTyVar-Tuple],
      $i < #ov($tau_i$).#kw("length")
        quad #ptyguarded($cal(D)$, $b$, $tau_i$, $a$)$,
      $#ptyguarded($cal(D)$, $b$, $#ttuple($#ov($tau_i$)$)$, $a$)$,
    ) $),
    $ #nrule(
      name: [GuardedTyVar-MutableBorrow-Promise],
      $tau_p != tau_c quad #ptyguarded($cal(D)$, $#lltrue$, $tau_p$, $a$)$,
      $#ptyguarded($cal(D)$, $b$, $#tmutb($kappa^?$, $tau_p$, $tau_c$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [GuardedTyVar-MutableBorrow-Current],
      $tau_p != tau_c quad #ptyguarded($cal(D)$, $#lltrue$, $tau_c$, $a$)$,
      $#ptyguarded($cal(D)$, $b$, $#tmutb($kappa^?$, $tau_p$, $tau_c$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [GuardedTyVar-MutableBorrow-Refl],
      $#ptyguarded($cal(D)$, $b$, $tau$, $a$)$,
      $#ptyguarded($cal(D)$, $b$, $#tmutb($kappa^?$, $tau$, $tau$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [GuardedTyVar-SharedBorrow],
      $#ptyguarded($cal(D)$, $b$, $tau$, $a$)$,
      $#ptyguarded($cal(D)$, $b$, $#tshrb($kappa^?$, $tau$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [GuardedTyVar-MutableLoan],
      $#ptyguarded($cal(D)$, $b$, $tau$, $a$)$,
      $#ptyguarded($cal(D)$, $b$, $#tmutl($kappa^?$, $tau$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [GuardedTyVar-SharedLoan],
      $#ptyguarded($cal(D)$, $b$, $tau$, $a$)$,
      $#ptyguarded($cal(D)$, $b$, $#tshrl($kappa^?$, $tau$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [GuardedTyVar-ReservedBorrow-Promise],
      $tau_p != tau_f quad #ptyguarded($cal(D)$, $#lltrue$, $tau_p$, $a$)$,
      $#ptyguarded($cal(D)$, $b$, $#tresb($kappa^?$, $tau_p$, $kappa'^?$, $tau_f$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [GuardedTyVar-ReservedBorrow-Future],
      $tau_p != tau_f quad #ptyguarded($cal(D)$, $#lltrue$, $tau_f$, $a$)$,
      $#ptyguarded($cal(D)$, $b$, $#tresb($kappa^?$, $tau_p$, $kappa'^?$, $tau_f$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [GuardedTyVar-ReservedBorrow-Refl],
      $#ptyguarded($cal(D)$, $b$, $tau$, $a$)$,
      $#ptyguarded($cal(D)$, $b$, $#tresb($kappa^?$, $tau$, $kappa'^?$, $tau$)$, $a$)$,
    ) $,
    [],
    $ #nrule(
      name: [GuardedTyVar-ReservedLoan-Promise],
      $tau_p != tau_c quad #ptyguarded($cal(D)$, $#lltrue$, $tau_p$, $a$)$,
      $#ptyguarded($cal(D)$, $b$, $#tresl($kappa^?$, $tau_p$, $tau_c$, $kappa'^?$, $tau_f$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [GuardedTyVar-ReservedLoan-Current],
      $tau_p != tau_c quad #ptyguarded($cal(D)$, $#lltrue$, $tau_c$, $a$)$,
      $#ptyguarded($cal(D)$, $b$, $#tresl($kappa^?$, $tau_p$, $tau_c$, $kappa'^?$, $tau_f$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [GuardedTyVar-ReservedLoan-Refl],
      $#ptyguarded($cal(D)$, $b$, $tau$, $a$)$,
      $#ptyguarded($cal(D)$, $b$, $#tresl($kappa^?$, $tau$, $tau$, $kappa'^?$, $tau_f$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [GuardedTyVar-ReservedLoan-Future],
      $#ptyguarded($cal(D)$, $b$, $tau_f$, $a$)$,
      $#ptyguarded($cal(D)$, $b$, $#tresl($kappa^?$, $tau_p$, $tau_c$, $kappa'^?$, $tau_f$)$, $a$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [GuardedTyVar-Adt-Arg],
      $j < #ov($tau_j$).#kw("length")
        quad #ptyguarded($cal(D)$, $b$, $tau_j$, $a$)$,
      $#ptyguarded($cal(D)$, $b$, $#tadt[$Tau$][$#ov($kappa^?$)$][$#ov($tau_j$)$]$, $a$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [GuardedTyVar-Adt-Guarded],
      $j < #ov($tau_j$).#kw("length")
        quad #dlookup($cal(D)$, $Tau$) = T_d
        quad C in T_d.#kw("constructors")
        quad phi in C.#kw("fields")$,
      $#ptyguarded($cal(D)$, $#llfalse$, $phi$, $#dat($T_d$, "typeVars", $j$).#kw("name")$)
        quad #ptyguarded($cal(D)$, $#lltrue$, $tau_j$, $a$)$,
      $#ptyguarded($cal(D)$, $b$, $#tadt[$Tau$][$#ov($kappa^?$)$][$#ov($tau_j$)$]$, $a$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [GuardedTyVar-Cons-Arg],
      $j < #ov($tau_j$).#kw("length")
        quad #ptyguarded($cal(D)$, $b$, $tau_j$, $a$)$,
      $#ptyguarded($cal(D)$, $b$, $#tcons($Tau$, $n$, $#ov($tau_j$)$, $#ov($upsilon$)$)$, $a$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [GuardedTyVar-Cons],
      $k < #ov($upsilon_k$).#kw("length")
        quad #ptyguarded($cal(D)$, $b$, $upsilon_k$, $a$)$,
      $#ptyguarded($cal(D)$, $b$, $#tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_k$)$)$, $a$)$,
    ) $),
    $ #nrule(
      name: [GuardedTyVar-Bottom],
      $#ptyguarded($cal(D)$, $b$, $tau$, $a$)$,
      $#ptyguarded($cal(D)$, $b$, $#tbot($tau$)$, $a$)$,
    ) $,
    [],
    $ #nrule(
      name: [GuardedTyVar-IfThenElse-Then],
      $#ptyguarded($cal(D)$, $b$, $tau_0$, $a$)$,
      $#ptyguarded($cal(D)$, $b$, $#tite($s$, $tau_0$, $tau_1$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [GuardedTyVar-IfThenElse-Else],
      $#ptyguarded($cal(D)$, $b$, $tau_1$, $a$)$,
      $#ptyguarded($cal(D)$, $b$, $#tite($s$, $tau_0$, $tau_1$)$, $a$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [GuardedTyVar-FnPtr-Param],
      $k < #ov($tau_k$).#kw("length")
        quad #ptyguarded($cal(D)$, $#lltrue$, $tau_k$, $a$)$,
      $#ptyguarded($cal(D)$, $b$, $#tfnptr($n$, $C$, $#ov($tau_k$)$, $tau_o$)$, $a$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [GuardedTyVar-FnPtr-Out],
      $#ptyguarded($cal(D)$, $#lltrue$, $tau_o$, $a$)$,
      $#ptyguarded($cal(D)$, $b$, $#tfnptr($n$, $C$, $#ov($tau$)$, $tau_o$)$, $a$)$,
    ) $),
  ),
  caption: [Type variables of a declared type below a function-pointer type or a give-back],
) <fig-llbca-tyguarded>
*Output lifetimes.* The _output lifetimes_ $#plftspos($cal(D)$, $tau$)$ of a BC type are its
free lifetimes at a positive or invariant position; the output occurrences protected by
#box[SubtypeMixed-FnPtr-Neg-Kill] (_Protected output lifetimes_, below) extend them to the bound
lifetimes and to the lifetimes above them. The judgement $#pposlft($cal(D)$, $#kw("variance")$, $tau$, $alpha$)$
states that the free lifetime $alpha$ occurs in $tau$ at a position which, relative to an
enclosing position of variance $#kw("variance")$, is not contravariant. The variance is
reversed at each parameter of a function-pointer type, composed with the declared variance at
each ADT argument, and becomes invariant under the promise and the current type of a mutable
borrow; the lifetime of a borrow and the lifetime arguments of an ADT take the current
variance; the fields of a constructor value take the current variance, its type arguments are
not read. The lifetimes of the where-clauses and the bound lifetimes of function-pointer types
are not included (in @fig-llbca-poslft, $alpha$ designates a free lifetime, while $kappa^?$
may be bound or $emptyset$). A conditional type $#tite($s$, $tau_0$, $tau_1$)$ has the output
lifetimes of both of its branches, at the same variance (#box[PosLifetime-IfThenElse]), so
that resolving the condition ($#kw("expand")$) never adds an output lifetime. No rule applies to
the other BC types (loans, reserved borrows, bottoms, …):
$
  #plftspos($cal(D)$, $tau$) ::= {alpha | #pposlft($cal(D)$, $#vcovar$, $tau$, $alpha$)}
$

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [PosLifetime-SharedBorrow-Lft],
      $#kw("variance") != #vcontra$,
      $#pposlft($cal(D)$, $#kw("variance")$, $#tshrb($alpha$, $tau$)$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [PosLifetime-SharedBorrow],
      $#pposlft($cal(D)$, $#kw("variance")$, $tau$, $alpha$)$,
      $#pposlft($cal(D)$, $#kw("variance")$, $#tshrb($kappa^?$, $tau$)$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [PosLifetime-MutableBorrow-Lft],
      $#kw("variance") != #vcontra$,
      $#pposlft($cal(D)$, $#kw("variance")$, $#tmutb($alpha$, $tau_p$, $tau_c$)$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [PosLifetime-MutableBorrow-Promise],
      $#pposlft($cal(D)$, $#vinv$, $tau_p$, $alpha$)$,
      $#pposlft($cal(D)$, $#kw("variance")$, $#tmutb($kappa^?$, $tau_p$, $tau_c$)$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [PosLifetime-MutableBorrow-Current],
      $#pposlft($cal(D)$, $#vinv$, $tau_c$, $alpha$)$,
      $#pposlft($cal(D)$, $#kw("variance")$, $#tmutb($kappa^?$, $tau_p$, $tau_c$)$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [PosLifetime-Box],
      $#pposlft($cal(D)$, $#kw("variance")$, $tau$, $alpha$)$,
      $#pposlft($cal(D)$, $#kw("variance")$, $#tbox($tau$)$, $alpha$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [PosLifetime-Tuple],
      $i < #ov($tau_i$).#kw("length")
        quad #pposlft($cal(D)$, $#kw("variance")$, $tau_i$, $alpha$)$,
      $#pposlft($cal(D)$, $#kw("variance")$, $#ttuple($#ov($tau_i$)$)$, $alpha$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [PosLifetime-Adt-Lft],
      $i < #ov($kappa^?_i$).#kw("length")
        quad #dlookup($cal(D)$, $Tau$) = T_d
        quad kappa^?_i = alpha
        quad #vcompose($#kw("variance")$, $dvariance(T_d, "lifetimes", i)$) != #vcontra$,
      $#pposlft($cal(D)$, $#kw("variance")$, $#tadt[$Tau$][$#ov($kappa^?_i$)$][$#ov($tau$)$]$, $alpha$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [PosLifetime-Adt-Arg],
      $j < #ov($tau_j$).#kw("length")
        quad #dlookup($cal(D)$, $Tau$) = T_d
        quad #pposlft($cal(D)$, $#vcompose($#kw("variance")$, $dvariance(T_d, "typeVars", j)$)$, $tau_j$, $alpha$)$,
      $#pposlft($cal(D)$, $#kw("variance")$, $#tadt[$Tau$][$#ov($kappa^?$)$][$#ov($tau_j$)$]$, $alpha$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [PosLifetime-Cons],
      $k < #ov($upsilon_k$).#kw("length")
        quad #pposlft($cal(D)$, $#kw("variance")$, $upsilon_k$, $alpha$)$,
      $#pposlft($cal(D)$, $#kw("variance")$, $#tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_k$)$)$, $alpha$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [PosLifetime-FnPtr-Param],
      $k < #ov($tau_k$).#kw("length")
        quad #pposlft($cal(D)$, $#vreverse($#kw("variance")$)$, $tau_k$, $alpha$)$,
      $#pposlft($cal(D)$, $#kw("variance")$, $#tfnptr($n$, $C$, $#ov($tau_k$)$, $tau_o$)$, $alpha$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [PosLifetime-FnPtr-Out],
      $#pposlft($cal(D)$, $#kw("variance")$, $tau_o$, $alpha$)$,
      $#pposlft($cal(D)$, $#kw("variance")$, $#tfnptr($n$, $C$, $#ov($tau$)$, $tau_o$)$, $alpha$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [PosLifetime-IfThenElse],
      $tau = tau_0 or tau = tau_1
        quad #pposlft($cal(D)$, $#kw("variance")$, $tau$, $alpha$)$,
      $#pposlft($cal(D)$, $#kw("variance")$, $#tite($s$, $tau_0$, $tau_1$)$, $alpha$)$,
    ) $),
  ),
  caption: [Lifetimes of a BC type at a non-contravariant position],
) <fig-llbca-poslft>

*Protected output lifetimes.* A leaf derived by #box[SubtypeMixed-FnPtr-Neg-Kill] reads its
comparison in $#lkill($Gamma$, $G'$)$, for a subset $G' subset.eq G$ (RC-22); in this paragraph
we write $G$ for this subset. At the non-contravariant positions of the right-hand side
$tau'_"fn"$, this comparison orders the lifetimes $o$ occurring there, in the contexts opened by
the binders of $tau'_"fn"$ and of the function-pointer types nested in it, and it differs from
the reading in $Gamma$ only where $o$ is ended by $#lkill($dot$, $G$)$, that is, where a chain
$o <= dots <= g$ with $g in G$ exists, possibly through the where-clauses of the opened binders
(extending a context ends a lifetime bounded by an ended one). The protection therefore ranges
over every such occurrence $o$, free or bound, at any depth, and asks that no chain from $o$ to
a lifetime of $G$ can ever be used. The judgement
$#pposocc($Gamma_b$, $G$, $cal(D)$, $Gamma$, $K$, $B$, $#kw("variance")$, $tau$, $Gamma'$, $K'$, $B'$, $o$)$
(@fig-llbca-posocc) states that $o$ occurs in $tau$ at a position which, relative to an
enclosing position of variance $#kw("variance")$, is not contravariant, read in the context
$Gamma'$ obtained from $Gamma$ by opening the binders of the function-pointer types of $tau$
which enclose the position. The set of stored constraints $K'$ extends $K$ with the
where-clauses of these binders, $#pstored($C$)$ denoting the constraints $alpha <= beta$
between two lifetimes of a list $C$ of optional constraints: unlike $Gamma'$, it is not
affected by the lifetimes that opening ends. The list $B'$ extends $B$ with the binders of
the function-pointer types at non-contravariant positions (at a contravariant position, BC
opens the binders with the clauses of the other side). It mirrors
$#box[#raw("pos_lifetime")]$ (@fig-llbca-poslft), except that the rules for function pointers
open the binders $#ov($beta$)$, fresh for the lifetimes of $Gamma$, of $K$, of $Gamma_b$, of
$G$ and of $tau$, and continue in $#lextend($Gamma$, $#ov($beta$)$, $#topen($#ov($beta$)$, $C$)$)$
on the opened parameters or output. An occurrence is _safe_,
$#psafe($Gamma_b$, $G$, $Gamma'$, $K$, $B$, $o$)$ (@fig-llbca-safe), read in the opened context
$Gamma'$, if it is anchored below by a
protected lifetime (#box[Safe-Anchor]: a lifetime $r$ frozen in $Gamma_b$, an anchor of
$Gamma_b$ for every ghost $g in G$ (RC-11, RC-22; the first premise follows from the second
when $G$ is not empty, since every anchor is frozen) and live in
$#lkill($Gamma_b$, $G$)$, with a path $#ppath($K$, $r$, $o$)$ of stored constraints
$r <= dots <= o$ in $K$; a chain $o <= dots <= g$ would then give $r <= dots <= g$), or if it
is one of the binders $B$ and all its upper bounds in $K$ are safe (#box[Safe-Bound]), or if
such a protected lifetime $r$ has a path $#ppath($K$, $r$, $d$)$ to a lifetime $d$ dead in
$Gamma'$ (#box[Safe-Dead]): the function pointer whose where-clauses give this path can then
not be called, since discharging them would need $r <= d$, that is, $r$ dead, which a frozen
lifetime never is. The path is read in $K$ rather than in $Gamma'$: it does not use
_Lft-Dead-Le_ (by which a dead lifetime is below every lifetime). Ending lifetimes may break a
path $#ppath($K$, $r$, $o$)$ of #box[Safe-Anchor], at a stored constraint $u <= v$ of
$Gamma$ removed because $u$ or $v$ is ended; $u$ is then ended (if $v <= a$ then $u <= v <= a$),
so the remaining prefix $#ppath($K$, $r$, $u$)$ ends at a dead lifetime and #box[Safe-Dead]
applies (RC-7). Conversely, the lifetime $d$ of #box[Safe-Dead] stays dead in the opened context:
ending lifetimes, adding constraints and freezing never revive a lifetime, and
#box[Reorg-FreshLifetime] and #box[Reorg-FreshGhost] add a lifetime $alpha in.not Gamma$ which,
the compared types being valid ($#jallvalid($Gamma$, $tau$)$, the lifetimes of the
where-clauses included), occurs neither in $tau$ nor in the constraints of $Gamma$. The lifetime
$d$ is $r$, a lifetime of a stored constraint of $Gamma$ or of a where-clause of $tau$, or an
opened binder, which can be re-chosen fresh for $alpha$; so $d != alpha$, and since $alpha$ is
in no constraint of $Gamma$ nor in $tau$, opening the binders in $Gamma union {alpha}$ ends
the same lifetimes as in $Gamma$, besides $alpha$ itself.
A type is protected
when all its live output occurrences are safe:
$
  #pprotected($Gamma_b$, $G$, $cal(D)$, $Gamma$, $tau$) ::= forall Gamma', K', B', o. thin
    #pposocc($Gamma_b$, $G$, $cal(D)$, $Gamma$, $Gamma.#kw("constraints")$, $#nil$, $#vcovar$, $tau$, $Gamma'$, $K'$, $B'$, $o$)
    and #jlftlive($Gamma'$, $o$) arrow.r.double #psafe($Gamma_b$, $G$, $Gamma'$, $K'$, $B'$, $o$)
$
Only the binders of the protected type itself (started from the empty list $B = #nil$) may be safe by
their upper bounds: the binders of the enclosing function-pointer types, opened in $Gamma$ by
#box[SubtypeMixed-FnPtr-Pos], must be anchored. For an output lifetime
$o in #plftspos($cal(D)$, $tau'_"fn"$)$, #box[Safe-Anchor] with $r = o$ asks that $o$ be frozen
in $Gamma_b$, an anchor of $Gamma_b$ for every $g in G$ and live in $#lkill($Gamma_b$, $G$)$; $#box[#raw("protected")]$ also accepts the
lifetimes above such an anchor, and covers the bound lifetimes and the lifetimes constrained by
the where-clauses.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [PosOccurrence-SharedBorrow-Lft],
      $#kw("variance") != #vcontra$,
      $#pposocc($Gamma_b$, $G$, $cal(D)$, $Gamma$, $K$, $B$, $#kw("variance")$, $#tshrb($alpha$, $tau$)$, $Gamma$, $K$, $B$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [PosOccurrence-SharedBorrow],
      $#pposocc($Gamma_b$, $G$, $cal(D)$, $Gamma$, $K$, $B$, $#kw("variance")$, $tau$, $Gamma'$, $K'$, $B'$, $o$)$,
      $#pposocc($Gamma_b$, $G$, $cal(D)$, $Gamma$, $K$, $B$, $#kw("variance")$, $#tshrb($kappa^?$, $tau$)$, $Gamma'$, $K'$, $B'$, $o$)$,
    ) $,
    $ #nrule(
      name: [PosOccurrence-MutableBorrow-Lft],
      $#kw("variance") != #vcontra$,
      $#pposocc($Gamma_b$, $G$, $cal(D)$, $Gamma$, $K$, $B$, $#kw("variance")$, $#tmutb($alpha$, $tau_p$, $tau_c$)$, $Gamma$, $K$, $B$, $alpha$)$,
    ) $,
    $ #nrule(
      name: [PosOccurrence-MutableBorrow-Promise],
      $#pposocc($Gamma_b$, $G$, $cal(D)$, $Gamma$, $K$, $B$, $#vinv$, $tau_p$, $Gamma'$, $K'$, $B'$, $o$)$,
      $#pposocc($Gamma_b$, $G$, $cal(D)$, $Gamma$, $K$, $B$, $#kw("variance")$, $#tmutb($kappa^?$, $tau_p$, $tau_c$)$, $Gamma'$, $K'$, $B'$, $o$)$,
    ) $,
    $ #nrule(
      name: [PosOccurrence-MutableBorrow-Current],
      $#pposocc($Gamma_b$, $G$, $cal(D)$, $Gamma$, $K$, $B$, $#vinv$, $tau_c$, $Gamma'$, $K'$, $B'$, $o$)$,
      $#pposocc($Gamma_b$, $G$, $cal(D)$, $Gamma$, $K$, $B$, $#kw("variance")$, $#tmutb($kappa^?$, $tau_p$, $tau_c$)$, $Gamma'$, $K'$, $B'$, $o$)$,
    ) $,
    $ #nrule(
      name: [PosOccurrence-Box],
      $#pposocc($Gamma_b$, $G$, $cal(D)$, $Gamma$, $K$, $B$, $#kw("variance")$, $tau$, $Gamma'$, $K'$, $B'$, $o$)$,
      $#pposocc($Gamma_b$, $G$, $cal(D)$, $Gamma$, $K$, $B$, $#kw("variance")$, $#tbox($tau$)$, $Gamma'$, $K'$, $B'$, $o$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [PosOccurrence-Tuple],
      $i < #ov($tau_i$).#kw("length")
        quad #pposocc($Gamma_b$, $G$, $cal(D)$, $Gamma$, $K$, $B$, $#kw("variance")$, $tau_i$, $Gamma'$, $K'$, $B'$, $o$)$,
      $#pposocc($Gamma_b$, $G$, $cal(D)$, $Gamma$, $K$, $B$, $#kw("variance")$, $#ttuple($#ov($tau_i$)$)$, $Gamma'$, $K'$, $B'$, $o$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [PosOccurrence-Adt-Lft],
      $i < #ov($kappa^?_i$).#kw("length")
        quad #dlookup($cal(D)$, $Tau$) = T_d
        quad kappa^?_i = alpha
        quad #vcompose($#kw("variance")$, $dvariance(T_d, "lifetimes", i)$) != #vcontra$,
      $#pposocc($Gamma_b$, $G$, $cal(D)$, $Gamma$, $K$, $B$, $#kw("variance")$, $#tadt[$Tau$][$#ov($kappa^?_i$)$][$#ov($tau$)$]$, $Gamma$, $K$, $B$, $alpha$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [PosOccurrence-Adt-Arg],
      $j < #ov($tau_j$).#kw("length")
        quad #dlookup($cal(D)$, $Tau$) = T_d
        quad #pposocc($Gamma_b$, $G$, $cal(D)$, $Gamma$, $K$, $B$, $#vcompose($#kw("variance")$, $dvariance(T_d, "typeVars", j)$)$, $tau_j$, $Gamma'$, $K'$, $B'$, $o$)$,
      $#pposocc($Gamma_b$, $G$, $cal(D)$, $Gamma$, $K$, $B$, $#kw("variance")$, $#tadt[$Tau$][$#ov($kappa^?$)$][$#ov($tau_j$)$]$, $Gamma'$, $K'$, $B'$, $o$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [PosOccurrence-Cons],
      $k < #ov($upsilon_k$).#kw("length")
        quad #pposocc($Gamma_b$, $G$, $cal(D)$, $Gamma$, $K$, $B$, $#kw("variance")$, $upsilon_k$, $Gamma'$, $K'$, $B'$, $o$)$,
      $#pposocc($Gamma_b$, $G$, $cal(D)$, $Gamma$, $K$, $B$, $#kw("variance")$, $#tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_k$)$)$, $Gamma'$, $K'$, $B'$, $o$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [PosOccurrence-FnPtr-Param],
      $tau = #tfnptr($n$, $C$, $#ov($tau_k$)$, $tau_o$)
        quad k < #ov($tau_k$).#kw("length")
        quad #pfreshv($n$, $#ov($beta$)$, $#plfts($Gamma$) union #plfts($K$) union #plfts($Gamma_b$) union G union #plfts($tau$)$)
        quad B_1 = (#kw("if") #kw("variance") = #vcontra #kw("then") B #kw("else") B plus.double #ov($beta$))$,
      $#pposocc($Gamma_b$, $G$, $cal(D)$, $#lextend($Gamma$, $#ov($beta$)$, $#topen($#ov($beta$)$, $C$)$)$, $K union #pstored($#topen($#ov($beta$)$, $C$)$)$, $B_1$, $#vreverse($#kw("variance")$)$, $#topen($#ov($beta$)$, $tau_k$)$, $Gamma'$, $K'$, $B'$, $o$)$,
      $#pposocc($Gamma_b$, $G$, $cal(D)$, $Gamma$, $K$, $B$, $#kw("variance")$, $tau$, $Gamma'$, $K'$, $B'$, $o$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [PosOccurrence-FnPtr-Out],
      $tau = #tfnptr($n$, $C$, $#ov($tau_k$)$, $tau_o$)
        quad #pfreshv($n$, $#ov($beta$)$, $#plfts($Gamma$) union #plfts($K$) union #plfts($Gamma_b$) union G union #plfts($tau$)$)
        quad B_1 = (#kw("if") #kw("variance") = #vcontra #kw("then") B #kw("else") B plus.double #ov($beta$))$,
      $#pposocc($Gamma_b$, $G$, $cal(D)$, $#lextend($Gamma$, $#ov($beta$)$, $#topen($#ov($beta$)$, $C$)$)$, $K union #pstored($#topen($#ov($beta$)$, $C$)$)$, $B_1$, $#kw("variance")$, $#topen($#ov($beta$)$, $tau_o$)$, $Gamma'$, $K'$, $B'$, $o$)$,
      $#pposocc($Gamma_b$, $G$, $cal(D)$, $Gamma$, $K$, $B$, $#kw("variance")$, $tau$, $Gamma'$, $K'$, $B'$, $o$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [PosOccurrence-IfThenElse],
      $tau = tau_0 or tau = tau_1
        quad #pposocc($Gamma_b$, $G$, $cal(D)$, $Gamma$, $K$, $B$, $#kw("variance")$, $tau$, $Gamma'$, $K'$, $B'$, $o$)$,
      $#pposocc($Gamma_b$, $G$, $cal(D)$, $Gamma$, $K$, $B$, $#kw("variance")$, $#tite($s$, $tau_0$, $tau_1$)$, $Gamma'$, $K'$, $B'$, $o$)$,
    ) $),
  ),
  caption: [Output occurrences of a BC type, with the binders opened],
) <fig-llbca-posocc>

#figure(
  grid(
    columns: 1,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Safe-Anchor],
      $r in Gamma_b.#kw("frozen")
        quad forall g in G. thin (g, r) in #lanchors($Gamma_b$)
        quad #jlftlive($#lkill($Gamma_b$, $G$)$, $r$)
        quad #ppath($K$, $r$, $o$)$,
      $#psafe($Gamma_b$, $G$, $Gamma$, $K$, $B$, $o$)$,
    ) $,
    $ #nrule(
      name: [Safe-Dead],
      $r in Gamma_b.#kw("frozen")
        quad forall g in G. thin (g, r) in #lanchors($Gamma_b$)
        quad #jlftlive($#lkill($Gamma_b$, $G$)$, $r$)
        quad #ppath($K$, $r$, $d$)
        quad #jlftdead($Gamma$, $d$)$,
      $#psafe($Gamma_b$, $G$, $Gamma$, $K$, $B$, $o$)$,
    ) $,
    $ #nrule(
      name: [Safe-Bound],
      $o in B
        quad forall gamma. thin (o <= gamma) in K arrow.r.double
          #psafe($Gamma_b$, $G$, $Gamma$, $K$, $B$, $gamma$)$,
      $#psafe($Gamma_b$, $G$, $Gamma$, $K$, $B$, $o$)$,
    ) $,
  ),
  caption: [Safe output occurrences],
) <fig-llbca-safe>

We write $tack.r_"ghost"$ for $tack.r_(#lghosts($Gamma$))$, whose function-pointer comparisons
are thus read in the typing context $#lghost($Gamma$)$ (and likewise
$#box[#raw("subtype")]_"ghost"$ and $#box[#raw("shared_subtype")]_"ghost"$): every use of the
mixed judgements in this document is at $G = #lghosts($Gamma$)$, for the lifetime context
$Gamma$ of the use, except for the premises read in a lifted $#lkill($Gamma$, $beta^?$)$ (the
give-backs and #box[MutableLoan-Right]), which keep the $G$ of the enclosing judgement; and
every use is at the polarity $circle.small$, except the pins and the links ($plus.minus Gamma$),
the comparisons of the views of values reached by a shared view and the promise premises of
#box[SharedSubtype-ReservedBorrow] and #box[SharedSubtype-CyclicReservedBorrow] ($plus.minus Gamma$ or
$plus.minus Gamma_b$, RC-18, RC-18c, see
_Definition (shared subtyping of an #llbca value as a BC type)_), and the premises of the rules for function pointers at these polarities. The #llbca judgements defined from these comparisons read them in
$tack.r_"ghost"$ of their own lifetime context, and their lifetime premises in $Gamma$: the
subtype sequences of the loans, the mixed typing
$#phas_type_mixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v$, $tau$)$ of values and the shared
subtyping of #llbca values (@sec-llbca-basic-defs), the subtyping of #llbca values and its
sequences $#box[#raw("subtypedValSequence")]$ (@sec-llbca-subtyping), and the subtyping of
environments (@sec-llbca-env-subtyping). Forgettability (of BC types and of #llbca values)
and the endable sources ($#box[#raw("endable_source")]$) are members of the family as well:
their lifetime premises are read in $Gamma$, their give-back comparisons and supertypes in
$tack.r_"ghost"$ (the give-backs of #box[Forgettable-MutableBorrow] and the typing of
#box[Forgettable-ReservedLoan] in the lifted $#lkill($Gamma$, $beta^?$)$ or
$#lkill($Gamma$, $alpha^?$)$ at $G = #lghosts($Gamma$)$, that is, at the $G$ of the enclosing
context, as in #box[ForgettableMixed-MutableBorrow]), their forgettability premises on BC types
in the mixed forgettability $tack.r_"ghost"$; only the endable disjunct of
$#box[#raw("endable_source")]$, BC's judgement $#box[#raw("endable")]$, is read in $Gamma$. The
checks of BC on type arguments (the forget clauses of #box[Rv-FnPtr], of the function pointers
of $#box[#raw("wf_value")]$ and of type-variable contexts) remain BC's forgettability in
$Gamma$: they are never transported along comparisons between values.

The mixed forgettability accepts more than BC's forgettability in $Gamma$: a mutable borrow
whose give-back holds only once a ghost has ended inside function-pointer types (its content
a function pointer retyped by the entry of a pointer call, its promise frozen before the entry)
is forgettable at $G = #lghosts($Gamma$)$ but not in $Gamma$. #llbca may thus forget values
that BC would not forget in $Gamma$, which is harmless for our purposes: in the simulation of
BC by #llbca, the #llbca step constructed for a BC step matches it, and BC checks the
forgettability of the BC image in $Gamma$, which gives the mixed one. The premises which carry the borrow-safety content of dropping a value (no live loan
is dropped: the deadness and subsumption conditions of the loans) are read in $Gamma$, as in
BC. When the lifetime of a forgotten borrow ends, its content is given back through
$#box[#raw("subtypedValSequence")]$, whose comparisons are themselves mixed: the function
pointers it gives back are re-pinned, at the polarity $plus.minus Gamma$ (#box[Subtype-FnPtr]), and the links
to the future types are read at $plus.minus Gamma$. Conversely,
reading forgettability in $Gamma$ would not be preserved by the invariant: a value below a
forgettable one in a comparison read in $tack.r_"ghost"$ need not be forgettable in
$Gamma$.

The principle is the following. Ghost lifetimes need a special reading only inside
function-pointer types. In a callee entered through a pointer call
(#box[Eval-CallPtr-Body-Return]), a ghost $gamma$ stands for lifetimes which had ended before
the entry. Inside a function-pointer type, a type frozen before the entry (a pin, the future
type of a loan, the content retained by a cyclic mutable borrow) may show $emptyset$ where the
view produced at or after the entry shows $gamma$, or a lifetime that the callee placed below
$gamma$: such a comparison only holds once these lifetimes have ended, as in
$#lkill($Gamma$, $G$)$. Relative to everything the callee itself derives, $gamma$ is an
ordinary live lifetime (BC checks the body with $gamma$ live), and outside function-pointer
types no such comparison arises: at top level, BC's $#box[#raw("callable")]$ forbids $emptyset$
at a call, so the lifetime skeleton of every comparison holds in $Gamma$. Reading the
comparisons in $#lghost($Gamma$)$ alone would lose this skeleton, with which other facts read
in $Gamma$ are composed (the shared view of a loan's content, a subtype sequence, a give-back),
and would end every lifetime below a ghost outside function-pointer types too; reading them in
$Gamma$ alone would reject the function-pointer comparisons which the pointer-call entry
establishes, and the rules which consume them (the shared reads, the copies, and the ending
rules which give a value back to a loan through $#box[#raw("subtypedValSequence")]$, whose
first step relates the value to a future type frozen before the entry). The mechanization
provides the following facts. (P-mono) A derivation in $Gamma$ (BC's judgement) gives one at
the polarity $+Gamma_b$, at any $G$ and any $Gamma_b$: every negative leaf is derived by
#box[SubtypeMixed-FnPtr-Neg-Local], and every other premise is a premise in $Gamma$. A derivation
at $+Gamma_b$ is also one at $plus.minus Gamma_b$ (#box[SubtypeMixed-FnPtr-Pos] applies at both),
so a derivation in $Gamma$ gives one at $plus.minus Gamma_b$ too. (P-trans) The mixed subtyping is transitive at
every polarity: #box[SubtypeMixed-Trans] is kept at every $epsilon$, and negative leaves are not
fused. (P-kill) A derivation at the polarity $+Gamma_b$ or $plus.minus Gamma_b$ gives one at $circle.small$ at
the same $G$: the positive premises in $Gamma$ and the leaves derived by
#box[SubtypeMixed-FnPtr-Neg-Local] give their counterparts in $#lkill($Gamma$, $G$)$, and the
leaves derived by #box[SubtypeMixed-FnPtr-Neg-Kill] are already read in
$#lkill($Gamma$, $G'$)$ for some $G' subset.eq G$, hence in $#lkill($Gamma$, $G$)$, including those below #box[SubtypeMixed-FnPtr-Link]; every pin and every
link thus yields a comparison at $circle.small$. On two function-pointer types, the mixed subtyping at $G$
and $circle.small$ is BC's subtyping in $#lkill($Gamma$, $G$)$. (P-sub) As in BC, the mixed
subtyping of a well-formed type implies its mixed shared subtyping at the same $epsilon$; and,
for a well-formed declaration context and a well-formed (closed) source type, as for
BC's forgettability, the mixed forgettability is transported backwards along the mixed
subtyping at the same $G$ and $epsilon$: a type below a forgettable one is forgettable. These
facts hold for the subtyping, the shared subtyping and the forgettability; they are proof
obligations of the mechanization. (P-fields) For a well-formed declaration context and a
well-formed source, two instantiations of an ADT related at $plus.minus Gamma_b$ have their
instantiated fields related at $plus.minus Gamma_b$ (and the fields of a constructor value below
an ADT type likewise): outside function-pointer types the fields are compared at the polarity
of the comparison from the arguments, and every function-pointer type of a field, or argument
of a nested ADT at a guarded position, mentions only guarded parameters, whose arguments are
also related in $Gamma$ by #box[SubtypeMixed-Adt] (RC-15), so that BC's variance soundness and
(P-mono) relate their instances. The shared analogue of (P-fields) holds likewise: the guarded
arguments are also related in $Gamma$ by BC's shared subtyping (#box[SharedSubtypeMixed-Adt],
RC-18b), so that BC's shared variance soundness relates the instances of the function-pointer
types of the fields in $Gamma$, a negative leaf read by #box[SharedSubtypeMixed-FnPtr-Neg-Local]
below #box[SharedSubtypeMixed-FnPtr-Link].

#[
  #show figure: set block(breakable: true)
  #let jsubmixed = jsubmixed.with(g: $G$)
  #let jssubmixed = jssubmixed.with(g: $G$)
  #let vsubmixed = vsubmixed.with(g: $G$)
  #let jforgetmixed = jforgetmixed.with(g: $G$)
#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SubtypeMixed-Refl],
      $$,
      $cal(D), Delta, Gamma, Alpha tack.r_G tau <= tau$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SubtypeMixed-Trans],
      $cal(D), Delta, Gamma, Alpha tack.r_G tau_0 <= tau_1$,
      $cal(D), Delta, Gamma, Alpha tack.r_G tau_1 <= tau_2$,
      $cal(D), Delta, Gamma, Alpha tack.r_G tau_0 <= tau_2$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SubtypeMixed-Literal-Value],
      $$,
      $#jsubmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $l i t$, $tau_(l i t)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SubtypeMixed-MutableBorrow],
      $Gamma tack.r alpha^? >= beta^? quad cal(D), Delta, Gamma, emptyset tack.r_G tau_"p" >= tau'_"p"$,
      $cal(D), Delta, Gamma, #plftfilter($Gamma$, $alpha^?$, $Alpha$) tack.r_G tau_"c" <= tau'_"c"$,
      $cal(D), Delta, Gamma, Alpha tack.r_G #tmutb($alpha^?$, $tau_"p"$, $tau_"c"$) <= #tmutb($beta^?$, $tau'_"p"$, $tau'_"c"$)$,
    ) $),
    $ #nrule(
      name: [SubtypeMixed-SharedBorrow],
      $Gamma tack.r alpha^? >= beta^? quad jssubmixed(cal(D), Delta, Gamma, tau, tau')$,
      $cal(D), Delta, Gamma, Alpha tack.r_G #tshrb($alpha^?$, $tau$) <= #tshrb($beta^?$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SubtypeMixed-MutableLoan],
      $Gamma tack.r alpha^? <= beta^? quad cal(D), Delta, Gamma, Alpha tack.r_G tau <= tau'$,
      $cal(D), Delta, Gamma, Alpha tack.r_G #tmutl($alpha^?$, $tau$) <= #tmutl($beta^?$, $tau'$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SubtypeMixed-ReservedBorrow],
      $Gamma tack.r alpha^? <= alpha'^? quad Gamma tack.r beta^? >= beta'^?$,
      $#jsubmixed($cal(D)$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $beta^?$, $Alpha$)$,
          $tau_p$, $tau'_p$)
        quad #jsubmixed($cal(D)$, $Delta$, $Gamma$, $emptyset$, $tau'_f$, $tau_f$)$,
      $#jsubmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$,
        $#tresb($alpha'^?$, $tau'_p$, $beta'^?$, $tau'_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SubtypeMixed-ReservedBorrow-Activate],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jsubmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$,
        $#tmutb($beta^?$, $tau_f$, $tau_p$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SubtypeMixed-ReservedBorrow-Right],
      $$,
      $#jsubmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$,
        $#tmutb($beta^?$, $tau_f$, $tau_p$)$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SubtypeMixed-ReservedLoan],
      $Gamma tack.r alpha^? >= alpha'^? quad Gamma tack.r beta^? <= beta'^?$,
      $#jsubmixed($cal(D)$, $Delta$, $Gamma$, $emptyset$, $tau'_p$, $tau_p$)
        quad #jsubmixed($cal(D)$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $alpha^?$, $Alpha$)$,
          $tau_c$, $tau'_c$)$,
      $#jsubmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau_f$, $tau'_f$)$,
      $#jsubmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$,
        $#tresl($alpha'^?$, $tau'_p$, $tau'_c$, $beta'^?$, $tau'_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SubtypeMixed-ReservedLoan-Activate],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jcompat($cal(D)$, $tau_c$, $tau_f$)$,
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("false")$,
        $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)$,
      $#jsubmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$,
        $#tmutl($beta^?$, $tau_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SubtypeMixed-ReservedLoan-Dead-Right],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jcompat($cal(D)$, $tau_p$, $tau_c$)
        quad #jcompat($cal(D)$, $tau_c$, $tau_f$)$,
      $#jsubmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$,
        $#tmutl($beta^?$, $tau_f$)$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$)$,
    ) $),
    $ #nrule(
      name: [SubtypeMixed-SharedLoan],
      $Gamma tack.r alpha^? <= beta^?
        quad cal(D), Delta, Gamma, Alpha union {beta^?} tack.r_G tau <= tau'$,
      $cal(D), Delta, Gamma, Alpha tack.r_G #tshrl($alpha^?$, $tau$) <= #tshrl($beta^?$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SubtypeMixed-SharedLoan-Subsumed],
      $beta^? in Alpha quad Gamma tack.r alpha^? <= beta^?
        quad cal(D), Delta, Gamma, Alpha tack.r_G tau <= tau'$,
      $cal(D), Delta, Gamma, Alpha tack.r_G #tshrl($alpha^?$, $tau$) <= tau'$,
    ) $,
    $ #nrule(
      name: [SubtypeMixed-Box],
      $cal(D), Delta, Gamma, Alpha tack.r_G tau <= tau'$,
      $cal(D), Delta, Gamma, Alpha tack.r_G #tbox($tau$) <= #tbox($tau'$)$,
    ) $,
    $ #nrule(
      name: [SubtypeMixed-Bot],
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("false")$, $tau$)
        quad #jcompat($cal(D)$, $tau_b$, $tau$)$,
      $cal(D), Delta, Gamma, Alpha tack.r_G tau <= #tbot($tau_b$)$,
    ) $,
    $ #nrule(
      name: [SubtypeMixed-MutableLoan-Dead-Left],
      $Gamma tack.r #ldead($alpha^?$) quad cal(D), Delta, Gamma, Alpha tack.r_G tau <= tau'$,
      $cal(D), Delta, Gamma, Alpha tack.r_G #tmutl($alpha^?$, $tau$) <= tau'$,
    ) $,
    $ #nrule(
      name: [SubtypeMixed-SharedLoan-Dead-Left],
      $Gamma tack.r #ldead($alpha^?$) quad cal(D), Delta, Gamma, Alpha tack.r_G tau <= tau'$,
      $cal(D), Delta, Gamma, Alpha tack.r_G #tshrl($alpha^?$, $tau$) <= tau'$,
    ) $,
    $ #nrule(
      name: [SubtypeMixed-MutableLoan-Right],
      $cal(D), Delta, #lkill($Gamma$, $alpha^?$), Alpha tack.r_G tau <= tau'$,
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("true")$, $tau$)$,
      $cal(D), Delta, Gamma, Alpha tack.r_G tau <= #tmutl($alpha^?$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SubtypeMixed-MutableLoan-Same],
      $cal(D), Delta, Gamma, Alpha tack.r_G tau <= tau'$,
      $cal(D), Delta, Gamma, Alpha tack.r_G tau <= #tmutl($alpha^?$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SubtypeMixed-SharedLoan-Right],
      $cal(D), Delta, Gamma, Alpha union {alpha^?} tack.r_G tau <= tau'$,
      $cal(D), Delta, Gamma, Alpha tack.r_G tau <= #tshrl($alpha^?$, $tau'$)$,
    ) $,
    [],

    grid.cell(colspan: 2,
    $ #nrule(
      name: [SubtypeMixed-Tuple],
      $#ov($tau_i$).#kw("length") = #ov($tau'_i$).#kw("length")$,
      $forall i. quad cal(D), Delta, Gamma, Alpha tack.r_G tau_i <= tau'_i$,
      $cal(D), Delta, Gamma, Alpha tack.r_G (#ov($tau_i$)) <= (#ov($tau'_i$))$,
    ) $),

    grid.cell(colspan: 2,
    $ #nrule(
      name: [SubtypeMixed-Adt],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#ov($alpha^?_i$).#kw("length") = #ov($alpha'^?_i$).#kw("length")
        quad #ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")$,
      $forall i. quad vlftcomp(Gamma, dvariance(T_d, "lifetimes", i), alpha^?_i, alpha'^?_i)$,
      $forall j. quad vsubmixed(cal(D), Delta, Gamma, dvariance(T_d, "typeVars", j), tau_j, tau'_j)$,
      $forall j. quad epsilon != circle.small arrow.r.double #ptyparamguarded($cal(D)$, $T_d$, $j$) arrow.r.double
        #vsubtype($cal(D)$, $#tobc($Delta$)$, $Gamma$, $dvariance(T_d, "typeVars", j)$, $tau_j$, $tau'_j$)$,
      $cal(D), Delta, Gamma, Alpha tack.r_G #tadt[$Tau$][$#ov($alpha^?_i$)$][$#ov($tau_j$)$]
        <= #tadt[$Tau$][$#ov($alpha'^?_i$)$][$#ov($tau'_j$)$]$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SubtypeMixed-Cons],
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $#ov($upsilon_k$).#kw("length") = #ov($upsilon'_k$).#kw("length")$,
      $forall k. quad cal(D), Delta, Gamma, Alpha tack.r_G upsilon_k <= upsilon'_k$,
      $cal(D), Delta, Gamma, Alpha tack.r_G
        #tcons($Tau$, $n$, $#ov($tau_j$)$, $#ov($upsilon_k$)$)
        <=
        #tcons($Tau$, $n$, $#ov($tau'_j$)$, $#ov($upsilon'_k$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SubtypeMixed-Cons-Adt],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#ov($alpha'^?_i$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length")$,
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $n < #dfield($T_d$, "constructors").#kw("length")$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha'^?_i,
        #dat($T_d$, "typeVars", $j$) |-> tau'_j}$,
      $#ov($upsilon_k$).#kw("length") = #dcons($T_d$, $n$).#kw("fields").#kw("length")$,
      $forall k. quad cal(D), Delta, Gamma, Alpha tack.r_G upsilon_k <=
        #tsubst($sigma$, dconsfield($T_d$, $n$, $k$))$,
      $cal(D), Delta, Gamma, Alpha tack.r_G
        #tcons($Tau$, $n$, $#ov($tau_j$)$, $#ov($upsilon_k$)$)
        <= #tadt[$Tau$][$#ov($alpha'^?_i$)$][$#ov($tau'_j$)$]$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SubtypeMixed-Adt-Struct],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#ov($alpha^?_i$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length")$,
      $#dfield($T_d$, "constructors").#kw("length") = 1$,
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha^?_i,
        #dat($T_d$, "typeVars", $j$) |-> tau_j}$,
      $#ov($upsilon_k$).#kw("length") = #dcons($T_d$, $0$).#kw("fields").#kw("length")$,
      $forall k. quad cal(D), Delta, Gamma, Alpha tack.r_G
        #tsubst($sigma$, dconsfield($T_d$, $0$, $k$)) <= upsilon_k$,
      $cal(D), Delta, Gamma, Alpha tack.r_G #tadt[$Tau$][$#ov($alpha^?_i$)$][$#ov($tau_j$)$]
        <=
        #tcons($Tau$, $0$, $#ov($tau'_j$)$, $#ov($upsilon_k$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SubtypeMixed-FnPtr],
      $epsilon = circle.small
        quad tau_"fn" = #tfnptr($n$, $C$, $#ov($tau_k$)$, $tau$)
        quad tau'_"fn" = #tfnptr($n$, $C'$, $#ov($tau'_k$)$, $tau'$)$,
      $#jsubtype($cal(D)$, $#tobc($Delta$)$, $#lkill($Gamma$, $G$)$, $Alpha$, $tau_"fn"$, $tau'_"fn"$)$,
      $#jsubmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau_"fn"$, $tau'_"fn"$, p: $epsilon$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SubtypeMixed-FnPtr-Pos],
      $epsilon in {+Gamma_b, plus.minus Gamma_b}
        quad tau_"fn" = #tfnptr($n$, $C$, $#ov($tau_k$)$, $tau$)
        quad tau'_"fn" = #tfnptr($n$, $C'$, $#ov($tau'_k$)$, $tau'$)
        quad #ov($tau_k$).#kw("length") = #ov($tau'_k$).#kw("length")$,
      $#pfreshv($n$, $#ov($beta$)$, $#plfts($Gamma$) union #plfts($Gamma_b$) union G union #plfts($tau_"fn"$) union #plfts($tau'_"fn"$)$)
        quad Gamma' = #lextend($Gamma$, $#ov($beta$)$, $#topen($#ov($beta$)$, $C'$)$)
        quad Gamma' tack.r #topen($#ov($beta$)$, $C$)$,
      $forall k. quad #jsubmixed($cal(D)$, $Delta$, $Gamma'$, $emptyset$,
          $#topen($#ov($beta$)$, $tau'_k$)$, $#topen($#ov($beta$)$, $tau_k$)$, p: $-Gamma_b$)$,
      $#jsubmixed($cal(D)$, $Delta$, $Gamma'$, $emptyset$,
          $#topen($#ov($beta$)$, $tau$)$, $#topen($#ov($beta$)$, $tau'$)$, p: $+Gamma_b$)$,
      $#jsubmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau_"fn"$, $tau'_"fn"$, p: $epsilon$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SubtypeMixed-FnPtr-Link],
      $tau_"fn" = #tfnptr($n$, $C$, $#ov($tau_k$)$, $tau$)
        quad tau'_"fn" = #tfnptr($n$, $C'$, $#ov($tau'_k$)$, $tau'$)$,
      $#jsubmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau_"fn"$, $tau'_"fn"$, p: $-Gamma_b$)$,
      $#jsubmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau_"fn"$, $tau'_"fn"$, p: $plus.minus Gamma_b$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SubtypeMixed-FnPtr-Neg-Kill],
      $tau_"fn" = #tfnptr($n$, $C$, $#ov($tau_k$)$, $tau$)
        quad tau'_"fn" = #tfnptr($n$, $C'$, $#ov($tau'_k$)$, $tau'$)
        quad G' subset.eq G$,
      $#jsubtype($cal(D)$, $#tobc($Delta$)$, $#lkill($Gamma$, $G'$)$, $Alpha$, $tau_"fn"$, $tau'_"fn"$)$,
      $#ppuretype($tau'_"fn"$)
        quad #pprotected($Gamma_b$, $G'$, $cal(D)$, $Gamma$, $tau'_"fn"$)$,
      $#jsubmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau_"fn"$, $tau'_"fn"$, p: $-Gamma_b$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SubtypeMixed-FnPtr-Neg-Local],
      $tau_"fn" = #tfnptr($n$, $C$, $#ov($tau_k$)$, $tau$)
        quad tau'_"fn" = #tfnptr($n$, $C'$, $#ov($tau'_k$)$, $tau'$)$,
      $#jsubtype($cal(D)$, $#tobc($Delta$)$, $Gamma$, $Alpha$, $tau_"fn"$, $tau'_"fn"$)$,
      $#jsubmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau_"fn"$, $tau'_"fn"$, p: $-Gamma_b$)$,
    ) $),
    $ #nrule(
      name: [SubtypeMixed-Symbolic-Elim],
      $$,
      $#jsubmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$,
        $#tsymb($s$, $tau_"lit"$)$, $tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [SubtypeMixed-SymbolicSubtype],
      $#jsubmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau_"lit"$, $tau'_"lit"$)$,
      $#jsubmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$,
        $#tsymb($s$, $tau_"lit"$)$, $#tsymb($s$, $tau'_"lit"$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SubtypeMixed-IfThenElse],
      $#jsubmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau_0$, $tau'_0$)
        quad #jsubmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau_1$, $tau'_1$)$,
      $#jsubmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$,
        $#tite($s$, $tau_0$, $tau_1$)$, $#tite($s$, $tau'_0$, $tau'_1$)$)$,
    ) $),
  ),
  caption: [Mixed subtyping (definition)],
) <fig-llbca-mixed-sub>
]

#[
  #show figure: set block(breakable: true)
  #let jforgetmixed = jforgetmixed.with(g: $G$)
  #let jsubmixed = jsubmixed.with(g: $G$)
#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ForgettableMixed-Var],
      $#jtyforget($Delta$, $a$)$,
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $a$)$,
    ) $,
    $ #nrule(
      name: [ForgettableMixed-Box],
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("true")$, $tau$)$,
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $#tbox($tau$)$)$,
    ) $,
    $ #nrule(
      name: [ForgettableMixed-Literal],
      $$,
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [ForgettableMixed-SharedBorrow],
      $$,
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tshrb($beta^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [ForgettableMixed-Bot],
      $$,
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tbot($tau$)$)$,
    ) $,
    $ #nrule(
      name: [ForgettableMixed-FnPtr],
      $$,
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tfnptr($n$, $C$, $#ov($tau$)$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [ForgettableMixed-Tuple],
      $forall i. quad #jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $tau_i$)$,
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $(#ov($tau_i$))$)$,
    ) $,
    $ #nrule(
      name: [ForgettableMixed-MutableLoan],
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $tau$)
        quad #kw("inside") = #kw("true") or Gamma tack.r #ldead($beta^?$)$,
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tmutl($beta^?$, $tau$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ForgettableMixed-SharedLoan],
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $tau$)$,
      $#kw("inside") = #kw("true") or Gamma tack.r #ldead($beta^?$)
        or (exists gamma^? in Alpha, Gamma tack.r beta^? <= gamma^?)$,
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tshrl($beta^?$, $tau$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ForgettableMixed-MutableBorrow],
      $#jsubmixed($cal(D)$, $Delta$, $#lkill($Gamma$, $beta^?$)$, $emptyset$, $tau_c$, $tau_p$)
        quad #jforgetmixed($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("true")$,
          $tau_c$)$,
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tmutb($beta^?$, $tau_p$, $tau_c$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ForgettableMixed-ReservedBorrow],
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tmutb($beta^?$, $tau_f$, $tau_p$)$)$,
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ForgettableMixed-ReservedLoan],
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)$,
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$,
        $Alpha$, $#kw("inside")$, $#tmutl($beta^?$, $tau_f$)$)$,
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ForgettableMixed-Adt],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#dfield($T_d$, "lifetimes").#kw("length") = #ov($alpha^?$).#kw("length")
        quad #dfield($T_d$, "typeVars").#kw("length") = #ov($tau_j$).#kw("length")$,
      $#padtlftforgettable($cal(D)$, $Gamma$, $Tau$, $#ov($alpha^?$)$)$,
      $forall j. quad #dat($T_d$, "forget", $j$) arrow.r.double
        #jforgetmixed($cal(D)$, $Delta$, $Gamma$, $emptyset$,
          $#kw("false")$, $tau_j$)$,
      $forall j. quad epsilon != circle.small arrow.r.double #dat($T_d$, "forget", $j$) arrow.r.double
        #ptyparamguarded($cal(D)$, $T_d$, $j$) arrow.r.double
        #jforgetbc($cal(D)$, $#tobc($Delta$)$, $Gamma$, $emptyset$, $#kw("false")$, $tau_j$)$,
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau_j$)$]$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ForgettableMixed-Cons],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#dfield($T_d$, "typeVars").#kw("length") = #ov($tau$).#kw("length")$,
      $n < #dfield($T_d$, "constructors").#kw("length")$,
      $#ov($upsilon_k$).#kw("length") = #dcons($T_d$, $n$).#kw("fields").#kw("length")$,
      $forall k. quad #jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $upsilon_k$)$,
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_k$)$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ForgettableMixed-Struct],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#dfield($T_d$, "lifetimes").#kw("length") = #ov($alpha^?_i$).#kw("length")
        quad #dfield($T_d$, "typeVars").#kw("length") = #ov($tau_j$).#kw("length")$,
      $#dfield($T_d$, "constructors").#kw("length") = 1$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha^?_i,
        #dat($T_d$, "typeVars", $j$) |-> tau_j}$,
      $forall k. quad #jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        tsubst($sigma$, dconsfield($T_d$, $0$, $k$)))$,
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tadt[$Tau$][$#ov($alpha^?_i$)$][$#ov($tau_j$)$]$)$,
    ) $),
    $ #nrule(
      name: [ForgettableMixed-Symbolic],
      $$,
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tsymb($s$, $tau_"lit"$)$)$,
    ) $,
    $ #nrule(
      name: [ForgettableMixed-IfThenElse],
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $tau_0$)
        quad #jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $tau_1$)$,
      $#jforgetmixed($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tite($s$, $tau_0$, $tau_1$)$)$,
    ) $,),
  caption: [Mixed forgettability (definition)],
) <fig-llbca-mixed-forget>
]

At $epsilon != circle.small$, #box[ForgettableMixed-Adt] also asks the forget-marked arguments at
guarded positions (RC-15) to be forgettable in $Gamma$ by BC's forgettability (RC-16).
(P-fields-forget) For a well-formed declaration context, the instantiated fields of an ADT
forgettable at $epsilon$ are forgettable at $epsilon$: the declaration's own forgettability is
instantiated node by node, the structural nodes at $epsilon$, a forget-marked parameter at an
unguarded position by the forgettability of its argument at $epsilon$, a declared borrow with
different endpoints (whose give-back is an arbitrary derivation of the declaration, possibly
through intermediate types) or a nested ADT argument at a guarded position, whose endpoints
mention only guarded parameters (RC-17), by BC's own instantiation in $Gamma$ at the arguments
of the guarded parameters and at $()$ for the other ones (which covers the intermediate types)
and (P-mono), and a declared borrow with equal endpoints by #box[SubtypeMixed-Refl] at $epsilon$
for its give-back and the forgettability of its borrowed type at $epsilon$ (RC-17b).
Without the premise this fails at $plus.minus Gamma_b$: a give-back
$"fn"() -> tau <= "fn"() -> bot_tau$ of a field needs $tau$ forgettable at $+Gamma_b$ or in
$Gamma$, not only at $plus.minus Gamma_b$.

#[
  #show figure: set block(breakable: true)
  #let jssubmixed = jssubmixed.with(g: $G$)
  #let vssubmixed = vssubmixed.with(g: $G$)
#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [SharedSubtypeMixed-Refl],
      $$,
      $cal(D), Delta, Gamma tack.r_G tau ssubtype tau$,
    ) $,
    $ #nrule(
      name: [SharedSubtypeMixed-Trans],
      $#jssubmixed($cal(D)$, $Delta$, $Gamma$, $tau_0$, $tau_1$)
        quad #jssubmixed($cal(D)$, $Delta$, $Gamma$, $tau_1$, $tau_2$)$,
      $#jssubmixed($cal(D)$, $Delta$, $Gamma$, $tau_0$, $tau_2$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtypeMixed-Literal-Value],
      $$,
      $#jssubmixed($cal(D)$, $Delta$, $Gamma$, $l i t$, $tau_(l i t)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtypeMixed-MutableBorrow],
      $Gamma tack.r alpha^? >= beta^?$,
      $#jssubmixed($cal(D)$, $Delta$, $Gamma$, $tau'_"p"$, $tau_"p"$)
        quad cal(D), Delta, Gamma tack.r_G tau_"c" ssubtype tau'_"c"$,
      $cal(D), Delta, Gamma tack.r_G #tmutb($alpha^?$, $tau_"p"$, $tau_"c"$) ssubtype #tmutb($beta^?$, $tau'_"p"$, $tau'_"c"$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtypeMixed-SharedBorrow],
      $Gamma tack.r alpha^? >= beta^? quad jssubmixed(cal(D), Delta, Gamma, tau, tau')$,
      $cal(D), Delta, Gamma tack.r_G #tshrb($alpha^?$, $tau$) ssubtype #tshrb($beta^?$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtypeMixed-MutableLoan],
      $Gamma tack.r alpha^? <= beta^? quad cal(D), Delta, Gamma tack.r_G tau ssubtype tau'$,
      $cal(D), Delta, Gamma tack.r_G #tmutl($alpha^?$, $tau$) ssubtype #tmutl($beta^?$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtypeMixed-SharedLoan],
      $cal(D), Delta, Gamma tack.r_G tau ssubtype tau'$,
      $cal(D), Delta, Gamma tack.r_G #tshrl($alpha^?$, $tau$) ssubtype #tshrl($beta^?$, $tau'$)$,
    ) $,
    [],
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtypeMixed-ReservedBorrow],
      $Gamma tack.r alpha^? <= alpha'^? quad Gamma tack.r beta^? >= beta'^?$,
      $#jssubmixed($cal(D)$, $Delta$, $Gamma$, $tau_p$, $tau'_p$)
        quad #jssubmixed($cal(D)$, $Delta$, $Gamma$, $tau'_f$, $tau_f$)$,
      $#jssubmixed($cal(D)$, $Delta$, $Gamma$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$,
        $#tresb($alpha'^?$, $tau'_p$, $beta'^?$, $tau'_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtypeMixed-ReservedBorrow-Activate],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jssubmixed($cal(D)$, $Delta$, $Gamma$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$,
        $#tmutb($beta^?$, $tau_f$, $tau_p$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtypeMixed-ReservedBorrow-Right],
      $$,
      $#jssubmixed($cal(D)$, $Delta$, $Gamma$,
        $#tmutb($beta^?$, $tau_f$, $tau_p$)$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtypeMixed-ReservedLoan],
      $Gamma tack.r alpha^? >= alpha'^? quad Gamma tack.r beta^? <= beta'^?$,
      $#jcompat($cal(D)$, $tau_p$, $tau'_p$)
        quad #jssubmixed($cal(D)$, $Delta$, $Gamma$, $tau_c$, $tau'_c$)
        quad #jssubmixed($cal(D)$, $Delta$, $Gamma$, $tau_f$, $tau'_f$)$,
      $#jssubmixed($cal(D)$, $Delta$, $Gamma$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$,
        $#tresl($alpha'^?$, $tau'_p$, $tau'_c$, $beta'^?$, $tau'_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtypeMixed-ReservedLoan-Activate],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jcompat($cal(D)$, $tau_p$, $tau_c$)
        quad #jcompat($cal(D)$, $tau_c$, $tau_f$)$,
      $#jssubmixed($cal(D)$, $Delta$, $Gamma$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$,
        $#tmutl($beta^?$, $tau_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtypeMixed-ReservedLoan-Dead-Right],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jcompat($cal(D)$, $tau_p$, $tau_c$)
        quad #jcompat($cal(D)$, $tau_c$, $tau_f$)$,
      $#jssubmixed($cal(D)$, $Delta$, $Gamma$,
        $#tmutl($beta^?$, $tau_f$)$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$)$,
    ) $),
    $ #nrule(
      name: [SharedSubtypeMixed-Box],
      $cal(D), Delta, Gamma tack.r_G tau ssubtype tau'$,
      $cal(D), Delta, Gamma tack.r_G #tbox($tau$) ssubtype #tbox($tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtypeMixed-Bot],
      $#jcompat($cal(D)$, $tau$, $tau_p$)$,
      $cal(D), Delta, Gamma tack.r_G tau ssubtype #tbot($tau_p$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtypeMixed-MutableLoan-Dead-Left],
      $Gamma tack.r #ldead($alpha^?$) quad cal(D), Delta, Gamma tack.r_G tau ssubtype tau'$,
      $cal(D), Delta, Gamma tack.r_G #tmutl($alpha^?$, $tau$) ssubtype tau'$,
    ) $,
    $ #nrule(
      name: [SharedSubtypeMixed-SharedLoan-Left],
      $cal(D), Delta, Gamma tack.r_G tau ssubtype tau'$,
      $cal(D), Delta, Gamma tack.r_G #tshrl($alpha^?$, $tau$) ssubtype tau'$,
    ) $,
    $ #nrule(
      name: [SharedSubtypeMixed-MutableLoan-Right],
      $cal(D), Delta, #lkill($Gamma$, $alpha^?$) tack.r_G tau ssubtype tau'$,
      $cal(D), Delta, Gamma tack.r_G tau ssubtype #tmutl($alpha^?$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtypeMixed-SharedLoan-Right],
      $cal(D), Delta, Gamma tack.r_G tau ssubtype tau'$,
      $cal(D), Delta, Gamma tack.r_G tau ssubtype #tshrl($alpha^?$, $tau'$)$,
    ) $,

    $ #nrule(
      name: [SharedSubtypeMixed-Tuple],
      $#ov($tau_i$).#kw("length") = #ov($tau'_i$).#kw("length")$,
      $forall i. quad cal(D), Delta, Gamma tack.r_G tau_i ssubtype tau'_i$,
      $cal(D), Delta, Gamma tack.r_G (#ov($tau_i$)) ssubtype (#ov($tau'_i$))$,
    ) $,
    [],

    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtypeMixed-Adt],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#ov($alpha^?_i$).#kw("length") = #ov($alpha'^?_i$).#kw("length")
        quad #ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")$,
      $forall i. quad vlftcomp(Gamma, dvariance(T_d, "lifetimes", i), alpha^?_i, alpha'^?_i)$,
      $forall j. quad
        vssubmixed(cal(D), Delta, Gamma, dvariance(T_d, "typeVars", j), tau_j, tau'_j)$,
      $forall j. quad epsilon != circle.small arrow.r.double #ptyparamguarded($cal(D)$, $T_d$, $j$) arrow.r.double
        #vssubtype($cal(D)$, $#tobc($Delta$)$, $Gamma$, $dvariance(T_d, "typeVars", j)$, $tau_j$, $tau'_j$)$,
      $cal(D), Delta, Gamma tack.r_G #tadt[$Tau$][$#ov($alpha^?_i$)$][$#ov($tau_j$)$]
        ssubtype #tadt[$Tau$][$#ov($alpha'^?_i$)$][$#ov($tau'_j$)$]$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtypeMixed-Cons],
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $#ov($upsilon_k$).#kw("length") = #ov($upsilon'_k$).#kw("length")$,
      $forall k. quad cal(D), Delta, Gamma tack.r_G upsilon_k ssubtype upsilon'_k$,
      $cal(D), Delta, Gamma tack.r_G
        #tcons($Tau$, $n$, $#ov($tau_j$)$, $#ov($upsilon_k$)$)
        ssubtype
        #tcons($Tau$, $n$, $#ov($tau'_j$)$, $#ov($upsilon'_k$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtypeMixed-Cons-Adt],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#ov($alpha'^?_i$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length")$,
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $n < #dfield($T_d$, "constructors").#kw("length")$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha'^?_i,
        #dat($T_d$, "typeVars", $j$) |-> tau'_j}$,
      $#ov($upsilon_k$).#kw("length") = #dcons($T_d$, $n$).#kw("fields").#kw("length")$,
      $forall k. quad cal(D), Delta, Gamma tack.r_G upsilon_k ssubtype
        #tsubst($sigma$, dconsfield($T_d$, $n$, $k$))$,
      $cal(D), Delta, Gamma tack.r_G
        #tcons($Tau$, $n$, $#ov($tau_j$)$, $#ov($upsilon_k$)$)
        ssubtype #tadt[$Tau$][$#ov($alpha'^?_i$)$][$#ov($tau'_j$)$]$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtypeMixed-Adt-Struct],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#ov($alpha^?_i$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length")$,
      $#dfield($T_d$, "constructors").#kw("length") = 1$,
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha^?_i,
        #dat($T_d$, "typeVars", $j$) |-> tau_j}$,
      $#ov($upsilon_k$).#kw("length") = #dcons($T_d$, $0$).#kw("fields").#kw("length")$,
      $forall k. quad cal(D), Delta, Gamma tack.r_G
        #tsubst($sigma$, dconsfield($T_d$, $0$, $k$)) ssubtype upsilon_k$,
      $cal(D), Delta, Gamma tack.r_G #tadt[$Tau$][$#ov($alpha^?_i$)$][$#ov($tau_j$)$]
        ssubtype
        #tcons($Tau$, $0$, $#ov($tau'_j$)$, $#ov($upsilon_k$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtypeMixed-FnPtr],
      $epsilon = circle.small
        quad tau_"fn" = #tfnptr($n$, $C$, $#ov($tau_k$)$, $tau$)
        quad tau'_"fn" = #tfnptr($n$, $C'$, $#ov($tau'_k$)$, $tau'$)$,
      $#jssubtype($cal(D)$, $#tobc($Delta$)$, $#lkill($Gamma$, $G$)$, $tau_"fn"$, $tau'_"fn"$)$,
      $#jssubmixed($cal(D)$, $Delta$, $Gamma$, $tau_"fn"$, $tau'_"fn"$, p: $epsilon$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtypeMixed-FnPtr-Pos],
      $epsilon in {+Gamma_b, plus.minus Gamma_b}
        quad tau_"fn" = #tfnptr($n$, $C$, $#ov($tau_k$)$, $tau$)
        quad tau'_"fn" = #tfnptr($n$, $C'$, $#ov($tau'_k$)$, $tau'$)
        quad #ov($tau_k$).#kw("length") = #ov($tau'_k$).#kw("length")$,
      $#pfreshv($n$, $#ov($beta$)$, $#plfts($Gamma$) union #plfts($Gamma_b$) union G union #plfts($tau_"fn"$) union #plfts($tau'_"fn"$)$)
        quad Gamma' = #lextend($Gamma$, $#ov($beta$)$, $#topen($#ov($beta$)$, $C'$)$)
        quad Gamma' tack.r #topen($#ov($beta$)$, $C$)$,
      $forall k. quad #jssubmixed($cal(D)$, $Delta$, $Gamma'$,
          $#topen($#ov($beta$)$, $tau'_k$)$, $#topen($#ov($beta$)$, $tau_k$)$, p: $-Gamma_b$)$,
      $#jssubmixed($cal(D)$, $Delta$, $Gamma'$,
          $#topen($#ov($beta$)$, $tau$)$, $#topen($#ov($beta$)$, $tau'$)$, p: $+Gamma_b$)$,
      $#jssubmixed($cal(D)$, $Delta$, $Gamma$, $tau_"fn"$, $tau'_"fn"$, p: $epsilon$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtypeMixed-FnPtr-Link],
      $tau_"fn" = #tfnptr($n$, $C$, $#ov($tau_k$)$, $tau$)
        quad tau'_"fn" = #tfnptr($n$, $C'$, $#ov($tau'_k$)$, $tau'$)$,
      $#jssubmixed($cal(D)$, $Delta$, $Gamma$, $tau_"fn"$, $tau'_"fn"$, p: $-Gamma_b$)$,
      $#jssubmixed($cal(D)$, $Delta$, $Gamma$, $tau_"fn"$, $tau'_"fn"$, p: $plus.minus Gamma_b$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtypeMixed-FnPtr-Neg-Kill],
      $tau_"fn" = #tfnptr($n$, $C$, $#ov($tau_k$)$, $tau$)
        quad tau'_"fn" = #tfnptr($n$, $C'$, $#ov($tau'_k$)$, $tau'$)
        quad G' subset.eq G$,
      $#jssubtype($cal(D)$, $#tobc($Delta$)$, $#lkill($Gamma$, $G'$)$, $tau_"fn"$, $tau'_"fn"$)$,
      $#ppuretype($tau'_"fn"$)
        quad #pprotected($Gamma_b$, $G'$, $cal(D)$, $Gamma$, $tau'_"fn"$)$,
      $#jssubmixed($cal(D)$, $Delta$, $Gamma$, $tau_"fn"$, $tau'_"fn"$, p: $-Gamma_b$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtypeMixed-FnPtr-Neg-Local],
      $tau_"fn" = #tfnptr($n$, $C$, $#ov($tau_k$)$, $tau$)
        quad tau'_"fn" = #tfnptr($n$, $C'$, $#ov($tau'_k$)$, $tau'$)$,
      $#jssubtype($cal(D)$, $#tobc($Delta$)$, $Gamma$, $tau_"fn"$, $tau'_"fn"$)$,
      $#jssubmixed($cal(D)$, $Delta$, $Gamma$, $tau_"fn"$, $tau'_"fn"$, p: $-Gamma_b$)$,
    ) $),
    $ #nrule(
      name: [SharedSubtypeMixed-Symbolic-Elim],
      $$,
      $#jssubmixed($cal(D)$, $Delta$, $Gamma$,
        $#tsymb($s$, $tau_"lit"$)$, $tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtypeMixed-SymbolicSubtype],
      $#jssubmixed($cal(D)$, $Delta$, $Gamma$, $tau_"lit"$, $tau'_"lit"$)$,
      $#jssubmixed($cal(D)$, $Delta$, $Gamma$,
        $#tsymb($s$, $tau_"lit"$)$, $#tsymb($s$, $tau'_"lit"$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtypeMixed-IfThenElse],
      $#jssubmixed($cal(D)$, $Delta$, $Gamma$, $tau_0$, $tau'_0$)
        quad #jssubmixed($cal(D)$, $Delta$, $Gamma$, $tau_1$, $tau'_1$)$,
      $#jssubmixed($cal(D)$, $Delta$, $Gamma$,
        $#tite($s$, $tau_0$, $tau_1$)$, $#tite($s$, $tau'_0$, $tau'_1$)$)$,
    ) $),),
  caption: [Mixed shared subtyping (definition)],
) <fig-llbca-mixed-ssub>
]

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
    #kw("constraints") = Gamma.#kw("constraints"), thin
    #kw("ghosts") = #lghosts($Gamma$), thin
    #kw("anchors") = {(g, r) in #lanchors($Gamma$) | g, r in Gamma.#kw("frozen")}} \
  #lfreezeptr($Gamma$) ::= {#kw("live") = Gamma.#kw("live"), thin
    #kw("frozen") = Gamma.#kw("live") union Gamma.#kw("frozen"), thin
    #kw("constraints") = Gamma.#kw("constraints"), thin
    #kw("ghosts") = #lghosts($Gamma$), \
    quad quad #kw("anchors") = #lanchors($Gamma$) union
      (#lghosts($Gamma$) without Gamma.#kw("frozen")) times Gamma.#kw("live")}
$
The anchors of the body context of a regular call (#box[Eval-Call-Body-Return],
#box[Eval-Call-Body-Stop]) are those of the caller that are frozen in the caller (RC-11): the
body freezes every live lifetime of the caller, but a lifetime frozen only by the call does not
anchor a protection, so that the links of the values returned to the caller (which the callee
builds from the caller's values only by transporting their protections) stay protected in the
caller context, where the lifetimes live but not frozen in the caller are not frozen any more
and may be placed below a ghost of the caller.

The body context $#lfreezeptr($Gamma_0$)$ of a function-pointer call
(#box[Eval-CallPtr-Body-Return], #box[Eval-CallPtr-Body-Stop]) differs from
$#lfreezeall($Gamma_0$)$ only by its anchors: every lifetime live in the caller is an anchor
for the ghost $gamma$ of the call, the only ghost not frozen in the caller (the ghosts of the
enclosing pointer calls are frozen by their own entries), and the anchors for the other ghosts
are those of the caller (RC-11b, RC-22). The entry creates protections: its environment subtyping moves an argument whose type
mentions a lifetime dead in $#lkill($Gamma_0$, $G$)$ to the collapse, which mentions $gamma$
instead, while the future types frozen before the entry keep the dead lifetime. A link between
such a content and its future type then holds only once $gamma$ is dead, as a
#box[SubtypeMixed-FnPtr-Neg-Kill] leaf whose right-hand side, the future type, has output
lifetimes which are in general live but not frozen in the caller (for instance, the content
$#tfnptr($0$, $#nil$, $#tshrb($gamma$, $#tu32$)$, $#tshrb($o$, $#tu32$)$)$ of an argument
borrow against its future type
$#tfnptr($0$, $#nil$, $#tshrb($emptyset$, $#tu32$)$, $#tshrb($o$, $#tu32$)$)$, for a lifetime
$o$ local to the caller; the parameters compare as $gamma <= emptyset$), and whose subset of
ghosts is $G' = {gamma}$ as long as the comparison needs no enclosing ghost dead: always in a
caller that is not itself in the body of a pointer call. In a nested call, an argument whose
re-instantiation replaces an occurrence of an enclosing ghost $g$ (or of a lifetime below it) by
$gamma$ while its future type keeps $g$ gives a leaf comparing $g$ with $gamma$, at
$G' supset.eq {g, gamma}$, whose output occurrences need anchors for $g$ too; a lifetime local
to the body of the outer call is an anchor for $gamma$ only, so the entry of such a nested call
is a proof obligation of the simulation (RC-24). Their protection needs these lifetimes as anchors for $gamma$, and
they are stable anchors for $gamma$ throughout the body: frozen there, as $gamma$, so that no
step of the body places them below $gamma$ (#box[Reorg-AddConstraint]
never orders two frozen lifetimes, and #box[Reorg-EndLifetimes] never ends a frozen lifetime).
At the return, the lifetimes frozen only by the call are not frozen any more in the caller,
whose anchors are its own: a protection of a returned value anchored at such a lifetime is not
one in the caller. The simulation therefore ends $gamma$ in the reorganization after the call
(the last premise of #box[Eval-CallPtr-Body-Return]), whose ghost has nothing below it
(_Returned ghosts_). A leaf of a returned value read in $#lkill($dot$, $G'$)$ is then read in
$#lkill($dot$, $G' without {gamma}$)$, in the caller: when $G' = {gamma}$ (always, in a caller
that is not itself in the body of a pointer call, whose only ghost is $gamma$), its comparison
holds in the caller context itself, by #box[SubtypeMixed-FnPtr-Neg-Local], and needs no
protection. In a nested call (in the body of an outer pointer call, whose ghost $g$ is frozen in
$Gamma_0$ and stays a ghost after the return), a leaf whose comparison also needs $g$ dead has
$g in G'$, so its protection is anchored at anchors for $g$, which are the caller's anchors for
$g$, frozen in the caller: it stays a protection against $G' without {gamma}$ in the caller
(RC-22). Without the indexing by the ghosts, such a leaf could be anchored only at a lifetime
frozen by the inner call, which the caller may place below $g$ after the return (RC-11b).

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
  #psubstfresh($sigma$, $f_d$, $Gamma$, $#ov($alpha$)$, $#ov($tau_j$)$, $Omega$) ::=
    & (forall beta beta' in.not #dfield($f_d$, "lifetimes"), thin
      sigma(beta) = sigma(beta') arrow.r.double beta = beta') and \
    & (forall beta in.not #dfield($f_d$, "lifetimes"), thin
      not (#jlftlive($Gamma$, $sigma(beta)$))
      and sigma(beta) in.not #ov($alpha$) \
    & quad and (forall j, thin sigma(beta) in.not #plfts($tau_j$))
      and sigma(beta) in.not #plfts($Omega$))
$

The argument typing of #box[Eval-Call-Body-Return] and #box[Eval-Call-Body-Stop] is read
with the mixed judgements $tack.r_"ghost"$, like every type comparison of #llbca: this deliberately makes the #llbca rules slightly more permissive than BC's (a
comparison between function-pointer types may use the deadness of the ghosts). This is
harmless for our purposes, which only require that every BC step be simulated by an #llbca
step (and the erasure to LLBC), not the converse.

Calling a function pointer $#avfnptr($f$, $#ov($tau_j$)$, $tau_"fn"$, $tau_("fn",0)$)$
(#box[Eval-CallPtr-Body-Return]) is similar to a regular call, but the lifetime
parameters of $f$ are instantiated with any live lifetimes satisfying its constraints
(the lifetimes $#ov($alpha_l$)$ of the statement are only used by BC), and some
lifetimes of the type arguments may have ended (they are $emptyset$). We thus
allow a reorganization before the call, to introduce the lifetimes and the
constraints we need (in practice: a fresh ghost lifetime $gamma$, by #box[Reorg-FreshGhost],
which #box[Reorg-AddConstraint] places below all the live lifetimes). The lifetime $gamma$ is a
_ghost_: it is live for the callee (BC checks the body with every lifetime parameter live)
but dead in the typing context $#lghost($Gamma_0$)$, in which the mixed judgements compare
function-pointer types (_Mixed judgements_ above): the arguments are typed in the mixed typing of
$Gamma_0$, and the coercion of the entry environment, an environment subtyping, reads its
comparisons in the mixed judgements of $Gamma_1$, as in a regular call. The lifetime
parameters are instantiated with live lifetimes, in practice $gamma$ when the stored or call
lifetime has ended. The type arguments are first _re-instantiated_ as in a pin
($#preinst($Gamma_0$, $tau_j$, $tau''_j$)$, _Definition (re-instantiation of the dead
lifetimes)_: an occurrence of a lifetime dead in $#lkill($Gamma_0$, $#lghosts($Gamma_0$)$)$,
$emptyset$ included, may become $emptyset$ or a ghost, $gamma$ included, independently at each
occurrence), then _collapsed_: every lifetime dead in $#lkill($Gamma_0$, $G$)$, $emptyset$
included, becomes $gamma$. Here $G$ is a set of ghosts of $Gamma_0$ containing $gamma$: the rule
allows any such $G$ and any such re-instantiation satisfying its premises, and the simulation
proof chooses them (RC-24). It instantiates the callee at the instance of the pin of the
visible type $tau_"fn"$ of the pointer: the lifetime parameters at its instance $#ov($kappa$)$
opened at the call lifetimes, and the type arguments at its re-instantiated type arguments
$#ov($tau'_j$)$, where the occurrences that the comparison of the pin reads dead are moved to
$gamma$; with this per-occurrence choice, $G = {gamma}$ suffices, and the collapse is over the
typing context $#lghost($Gamma_0$)$ outside any other pointer call. A per-lifetime collapse
of the stored type arguments is not enough in a nested call, made by the body of an outer
pointer call whose ghost $g$ is still live in $Gamma_0$: the pin may read one occurrence of $g$
(or of a lifetime below it) dead, so that the argument typing needs $gamma$ there, and keep
another one at an invariant position of the view, where the argument typing needs $g$ itself.
An enclosing ghost kept at such a position is also what the values that the callee returns, or
gives back through a borrow, must carry, as BC expects: collapsing it into $gamma$ would leave
them with a view mentioning $gamma$, which the reorganization ending $gamma$ after the call
cannot raise back to the enclosing ghost. That this instance satisfies the premises of the rule
and the clauses of $f$ is a proof obligation of the simulation. For a lifetime context $Gamma$,
$
  #pcollapse($Gamma$, $gamma$, $tau$) ::=
    #tsubst(${emptyset |-> gamma}$, $#tsubst(${beta |-> emptyset | Gamma tack.r #ldead($beta$)}$, $tau$)$)
$
is $tau$ in which every lifetime dead in $Gamma$, $emptyset$ included, is replaced by $gamma$; as
in #box[EndValue-FnPtr], neither substitution is applied inside the layout annotations (the
type of a bottom, the type arguments of a constructor application). The rule requires $gamma$
to be below every lifetime live in $#lkill($Gamma_0$, $G$)$, kept enclosing ghosts included.
Since $gamma$ is below every lifetime that the collapse does not replace, the collapse keeps the
constraints of $f$ satisfied (every ordering of $Gamma_0$ still holds between the collapsed
lifetimes) and keeps the real
lifetimes of the values the callee creates above their views. The entry coerces the arguments,
and with them borrow↔loan links and cyclic-mutable-borrow contents, in the mixed
judgements, in which the well-formedness of the entry state reads these comparisons too, so
their lifetime skeleton must hold in $Gamma_1$. At a
position outside function-pointer types, the view the entry moves to is either a lifetime live
in $#lghost($Gamma_0$)$, a kept enclosing ghost (or below one), or $gamma$ for a stored lifetime
that has ended; in the last case the comparison holds in $Gamma_0$ provided $gamma$ is below the
visible lifetime of the argument, which is live. The simulation proof therefore chooses the pre-call
reorganization so that $gamma$ is below *every* lifetime live in $Gamma_0$, including the
enclosing ghosts in $G$ and the lifetimes below them, not only those that the premise of the
rule covers: this is a choice of the proof, not a requirement of the rule. Under a
function-pointer type, a comparison may hold in $#lghost($Gamma_1$)$ only (the opened binders of
a signature are not ordered with $gamma$ in $Gamma_1$), as the mixed judgements allow.
The entry has no premise of its own on function pointers. The typing of the arguments in
$Gamma_0$ is read at the polarity $circle.small$ (it types their parts outside function-pointer
values: references in $Gamma_0$, function-pointer types behind borrows and loans in
$#lghost($Gamma_0$)$). The function-pointer values among the arguments are re-pinned by the
environment subtyping into $Omega_e$, through #box[Subtype-FnPtr], which checks the new view
against the signature of the function itself (@sec-llbca-subtyping): in $Omega_e$, every function
pointer carries the pin of its new view, read at $#lghosts($Gamma_1$)$. The set $G$ of the rule
only drives the collapse of the type arguments and the premise placing $gamma$ below the live
lifetimes; the pins are always read at the ghosts of the lifetime context, here
$#lghosts($Gamma_1$) = #lghosts($Gamma_0$)$, all frozen in $Gamma_1$. The links that the entry
produces (the comparisons at the polarity $plus.minus$ in $#box[#raw("wf_value")]$ and in the links
of @sec-llbca-environments which the coercion of the entry moves: the borrows of its arguments against
their future types, the promises and contents of the reserved and cyclic reserved pairs against the
promises of their borrows, which the environment subtyping moves through
#box[Subtype-ReservedLoan] and #box[Subtype-ReservedBorrow], the content of a cyclic mutable
borrow against the future type of its loan (the link between a cyclic mutable loan and its
borrow, re-established after #box[Subtype-CyclicMutableBorrow] re-pins the content: an output
lifetime dead in $tau_f$ which the re-pin turns into $gamma$ is compared as
$#tshrb($gamma$, $tau$)$ against $#tshrb($emptyset$, $tau$)$, which holds; in the steps which
mirror a BC step, the content is unchanged, $v'_c = v_c$), and the typings of the contents
which BC does not see) are subject to a proof obligation of the simulation, which concerns the set
$G$ of the entry and not $#lghosts($Gamma_0$)$: at each position of an output of such a link read
in $Gamma_1$ (an output reached through references, ADTs and the outputs of function-pointer
comparisons at $+$, not inside a negative leaf), every lifetime $s$ of the side of the value
that is dead in $#lkill($Gamma_0$, $G$)$ is dead in $Gamma_0$, so that the collapse does not
turn it into $gamma$ where the lifetime of the frozen side is live; otherwise the enclosing
function-pointer comparison is derived by #box[SubtypeMixed-FnPtr-Link], with the outputs of the
frozen side protected. The same obligation applies to the links that the other steps of the
simulation move or produce without a BC fact: the collapse of the type arguments and the
lifetime substitutions (which rename both sides of a link), and the return of a pointer call
(which moves the links of the returned environment back to $Gamma$). The premises of the
environment subtyping into $Omega_e$ which are read at $plus.minus Gamma$ because they
re-establish a link (the promise premise of #box[Subtype-MutableBorrow], the promise premise of
#box[Subtype-ReservedLoan], the future-type premises of #box[Subtype-ReservedBorrow] and
#box[Subtype-CyclicReservedBorrow], and, RC-16a, the forgettability premises of
#box[Subtype-VirtualMutableLoan] and #box[Subtype-VirtualMutableLoan-Right] on $v'$, of
#box[Subtype-ReservedLoan] on $v'_c$, of #box[Subtype-Bot] on $v'$ and of
#box[Subtype-Bot-Bot-Value] on $w$, whose give-backs are links) are subject to the same obligation, as part of the
requirement that a suitable choice of $G$ exists, with the _old_ type ($tau_p$, resp. $tau_f$,
before the entry) as the frozen side and the collapsed one ($tau'_p$, resp. $tau'_f$) as the
side of the value. This subsumes the obligation on the link itself, which follows from the
premise and the link before the entry by transitivity at $plus.minus$; the converse fails, so
the link version is not enough. In a nested call, let $tau_f = #tfnptr($0$, $emptyset$, $[]$,
$#tshrb($emptyset$, $#tu32$)$)$ be the future type of a loan and $tau_p = #tfnptr($0$,
$emptyset$, $[]$, $#tshrb($y$, $#tu32$)$)$ the promise of its borrow, with $y <= g$ for an
enclosing ghost $g$, $y$ live in $Gamma_0$, and let the collapse give $tau'_p = #tfnptr($0$,
$emptyset$, $[]$, $#tshrb($gamma$, $#tu32$)$)$. The link $tau'_p <= tau_f$ holds ($gamma$
against $emptyset$ at an output position), but the premise $tau_p >= tau'_p$ compares $gamma$
with the live $y$ at an output position: $G$ must be chosen so that $y$ is not turned into
$gamma$, or that comparison is derived by #box[SubtypeMixed-FnPtr-Link] with the outputs of
the old $tau_p$ protected. In the body of a callee, the steps which mirror a BC step produce
these four premises at $plus.minus Gamma$ from the premises of BC (which are derivations on BC
types, hence at every polarity), modulo the obligation above on the lifetime substitution
$sigma$ of the call, which renames both sides of the comparison. A comparison between
function-pointer types which holds only once the ghost has ended, through a parameter of a
parameter (the lifetime of the frozen side compared with the ghost being bound and at a
negative position), is admitted at $plus.minus$ when it lies in such a link: the parameters are
compared by a negative leaf (#box[SubtypeMixed-FnPtr-Pos]), derived by
#box[SubtypeMixed-FnPtr-Neg-Kill] in $#lkill($Gamma_1$, $G'$)$ ($gamma in G' subset.eq G$), whose premises on its right-hand
side, the parameter of the frozen type, are its purity and the protection of its live
output occurrences, among which that lifetime is not. The type-side collapse of a content which
BC does not see is not subject to the obligation: the retained content of a cyclic mutable
borrow among the arguments is re-pinned by #box[Subtype-CyclicMutableBorrow] together with
its current type, so a function pointer in it whose view has a dead output lifetime that the
collapse turns into $gamma$ (e.g. $#tfnptr($0$, $emptyset$, $[]$, $#tshrb($emptyset$, $tau$)$)$ becoming
$#tfnptr($0$, $emptyset$, $[]$, $#tshrb($gamma$, $tau$)$)$) carries the pin of its new view, which
the re-instantiation of the dead lifetimes admits ($gamma in Gamma.#kw("ghosts")$), and the
typing of the content at the new current type compares no old view with the new one. After the
call, we allow a
reorganization to go back to the original lifetime context $Gamma$ (in practice: we end
$gamma$, which removes it from the ghosts).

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
        avadt($Tau$, $c$, $#kw("cons")$, $#ov($alpha^?$)^?$,
          $#ov($tau$)$, $#ov($v$)$), $pi$)
        quad n_l = c$,
      $#jrefine($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega_l$)$,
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
      $forall gamma thin gamma' in Gamma.#kw("frozen"), thin
        #jlftle($Gamma_1$, $gamma$, $gamma'$) arrow.r.double #jlftle($Gamma$, $gamma$, $gamma'$)$,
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
      $forall gamma thin gamma' in Gamma.#kw("frozen"), thin
        #jlftle($Gamma_1$, $gamma$, $gamma'$) arrow.r.double #jlftle($Gamma$, $gamma$, $gamma'$)$,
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
        quad #ov($alpha_i$).#kw("length") = #dfield($f_d$, "lifetimes").#kw("length")
        quad #ov($tau_j$).#kw("length") = #dfield($f_d$, "typeVars").#kw("length")$,
      $forall j, thin #pwellformed($cal(D)$, $Delta$, $tau_j$)$,
      $m = #ov($o p_k$).#kw("length") = #dfield($f_d$, "inputs").#kw("length")
        quad forall i, thin sigma(#dat($f_d$, "lifetimes", $i$)) = alpha_i
        quad forall j, thin sigma(#dat($f_d$, "typeVars", $j$)) = tau_j$,
      $forall k < m, thin #jeval($cal(D)$, $Delta$, $Gamma$,
          $(\_ |-> v_(k-1), ..., \_ |-> v_0, Omega_k)$,
          $o p_k$, $v_k$,
          $(\_ |-> v_(k-1), ..., \_ |-> v_0, Omega_(k+1))$)$,
      $forall k < m, thin #phas_type_mixed($cal(D)$, $Delta$, $Gamma$, $emptyset$,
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
        $#ecall($p$, $f$, $#ov($alpha_i$)$, $#ov($tau_j$)$, $#ov($o p_k$)$)$,
        $#ostate($#runit$, $Gamma$, $Omega''$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Call-Body-Stop],
      $#dlookup($cal(D)$, $f$) = f_d
        quad #ov($alpha_i$).#kw("length") = #dfield($f_d$, "lifetimes").#kw("length")
        quad #ov($tau_j$).#kw("length") = #dfield($f_d$, "typeVars").#kw("length")$,
      $forall j, thin #pwellformed($cal(D)$, $Delta$, $tau_j$)$,
      $m = #ov($o p_k$).#kw("length") = #dfield($f_d$, "inputs").#kw("length")
        quad forall i, thin sigma(#dat($f_d$, "lifetimes", $i$)) = alpha_i
        quad forall j, thin sigma(#dat($f_d$, "typeVars", $j$)) = tau_j$,
      $forall k < m, thin #jeval($cal(D)$, $Delta$, $Gamma$,
          $(\_ |-> v_(k-1), ..., \_ |-> v_0, Omega_k)$,
          $o p_k$, $v_k$,
          $(\_ |-> v_(k-1), ..., \_ |-> v_0, Omega_(k+1))$)$,
      $forall k < m, thin #phas_type_mixed($cal(D)$, $Delta$, $Gamma$, $emptyset$,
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
        quad #jlftlive($Gamma_0$, $gamma$)
        quad gamma in G
        quad G subset.eq #lghosts($Gamma_0$)$,
      $forall alpha, thin #jlftlive($#lkill($Gamma_0$, $G$)$, $alpha$) arrow.r.double
        #jlftle($Gamma_0$, $gamma$, $alpha$)$,
      $#dlookup($cal(D)$, $f$) = f_d
        quad m = #ov($o p_k$).#kw("length") = #dfield($f_d$, "inputs").#kw("length")$,
      $#ov($tau_j$).#kw("length") = #dfield($f_d$, "typeVars").#kw("length")$,
      $forall i, thin #jlftlive($Gamma_0$, $sigma(#dat($f_d$, "lifetimes", $i$))$)
        quad #ov($tau''_j$).#kw("length") = #ov($tau_j$).#kw("length")
        quad forall j, thin #preinst($Gamma_0$, $tau_j$, $tau''_j$)$,
      $forall j, thin sigma(#dat($f_d$, "typeVars", $j$))
          = #pcollapse($#lkill($Gamma_0$, $G$)$, $gamma$, $tau''_j$)$,
      $forall k < m, thin #jeval($cal(D)$, $Delta$, $Gamma_0$,
          $(\_ |-> v_(k-1), ..., \_ |-> v_0, Omega_k)$,
          $o p_k$, $v_k$,
          $(\_ |-> v_(k-1), ..., \_ |-> v_0, Omega_(k+1))$)$,
      $forall k < m, thin #phas_type_mixed($cal(D)$, $Delta$, $Gamma_0$, $emptyset$,
        $v_k$, $#tsubst($sigma$, $(#dat($f_d$, "inputs", $k$)).#kw("type")$)$)$,
      $forall a in #dfield($f_d$, "typeVars"), thin #pwellformed($cal(D)$, $#tobc($Delta$)$, $sigma(a)$)
        quad forall (alpha <= beta) in #dfield($f_d$, "lifetimeConstraints"), thin
        #jlftle($Gamma_0$, $sigma(alpha)$, $sigma(beta)$)$,
      $#psubstfresh($sigma$, $f_d$, $Gamma_0$, $#ov($sigma(#dat($f_d$, "lifetimes", $i$))$)$,
          $#ov($sigma(#dat($f_d$, "typeVars", $j$))$)$, $Omega_m$)$,
      $Gamma_1 = #lfreezeptr($Gamma_0$)
        quad #jsubenv($cal(D)$, $Delta$, $Gamma_1$,
          $(#denvcall($f_d$, $sigma$, $#ov($v_k$)$), #eframe, Omega_m)$, $Omega_e$)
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
        quad #jplaceg($Gamma_0$, $Omega'_4$, $p$, $#kmut$,
          $v_"dest"$, $pi_"dest"$)
        quad #jcompat($cal(D)$, $v_"out"$, $v_"dest"$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma_0$, $emptyset$, $#kw("false")$,
          $v_"dest"$)$,
      $#poverwritable($(\_ |-> v_"out", Omega'_4)$, $v_"dest"$)$,
      $#jwrite($Omega'_4$, $pi_"dest"$, $v_"out"$, $Omega'_5$)
        quad Omega'_6 = #epushanon($Omega'_5$, $v_"dest"$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma_0$, $Omega'_6$, $Gamma$, $Omega''$)$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n + 1$,
        $#ecallptr($p$, $o p_f$, $#ov($alpha_l$)$, $#ov($o p_k$)$)$,
        $#ostate($#runit$, $Gamma$, $Omega''$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-CallPtr-Body-Stop],
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma_0$, $Omega_r$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma_0$, $Omega_r$, $o p_f$,
        $#avfnptr($f$, $#ov($tau_j$)$, $tau_"fn"$, $tau_("fn",0)$)$, $Omega_0$)
        quad #jlftlive($Gamma_0$, $gamma$)
        quad gamma in G
        quad G subset.eq #lghosts($Gamma_0$)$,
      $forall alpha, thin #jlftlive($#lkill($Gamma_0$, $G$)$, $alpha$) arrow.r.double
        #jlftle($Gamma_0$, $gamma$, $alpha$)$,
      $#dlookup($cal(D)$, $f$) = f_d
        quad m = #ov($o p_k$).#kw("length") = #dfield($f_d$, "inputs").#kw("length")$,
      $#ov($tau_j$).#kw("length") = #dfield($f_d$, "typeVars").#kw("length")$,
      $forall i, thin #jlftlive($Gamma_0$, $sigma(#dat($f_d$, "lifetimes", $i$))$)
        quad #ov($tau''_j$).#kw("length") = #ov($tau_j$).#kw("length")
        quad forall j, thin #preinst($Gamma_0$, $tau_j$, $tau''_j$)$,
      $forall j, thin sigma(#dat($f_d$, "typeVars", $j$))
          = #pcollapse($#lkill($Gamma_0$, $G$)$, $gamma$, $tau''_j$)$,
      $forall k < m, thin #jeval($cal(D)$, $Delta$, $Gamma_0$,
          $(\_ |-> v_(k-1), ..., \_ |-> v_0, Omega_k)$,
          $o p_k$, $v_k$,
          $(\_ |-> v_(k-1), ..., \_ |-> v_0, Omega_(k+1))$)$,
      $forall k < m, thin #phas_type_mixed($cal(D)$, $Delta$, $Gamma_0$, $emptyset$,
        $v_k$, $#tsubst($sigma$, $(#dat($f_d$, "inputs", $k$)).#kw("type")$)$)$,
      $forall a in #dfield($f_d$, "typeVars"), thin #pwellformed($cal(D)$, $#tobc($Delta$)$, $sigma(a)$)
        quad forall (alpha <= beta) in #dfield($f_d$, "lifetimeConstraints"), thin
        #jlftle($Gamma_0$, $sigma(alpha)$, $sigma(beta)$)$,
      $#psubstfresh($sigma$, $f_d$, $Gamma_0$, $#ov($sigma(#dat($f_d$, "lifetimes", $i$))$)$,
          $#ov($sigma(#dat($f_d$, "typeVars", $j$))$)$, $Omega_m$)$,
      $Gamma_1 = #lfreezeptr($Gamma_0$)
        quad #jsubenv($cal(D)$, $Delta$, $Gamma_1$,
          $(#denvcall($f_d$, $sigma$, $#ov($v_k$)$), #eframe, Omega_m)$, $Omega_e$)
        quad Omega_e = Omega_c, #eframe, Omega_m$,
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
        $#avliteral($#kw("transparent")$, $c$, symbol: $(s', #kw("vis"))^?$)$, $pi$)
        quad c in {#lltrue, #llfalse}$,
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
