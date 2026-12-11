#import "../helpers.typ": *

#let llbca = $"LLBC"^alpha$

#let layout(v) = llbcLayout($cal(D)$, v)
#let toLLBC(v, w) = jtollbc($cal(D)$, $Delta$, v, w)
#let inst(t) = $sigma_Delta (#t)$
#let erased-args(t) = $(#ov($#lerased$))_(#dfield(t, "lifetimes").#kw("length"))$
#let jvplace = llbcPlaceVal
#let jvcopy(v, w) = llbcCopy($cal(D)$, v, w)
#let pnosharedborrow = llbcNoSharedBorrow
#let jvmove = llbcMoveable
#let jvsub = llbcSubtype
#let jvreorg(o, o2) = llbcReorg($cal(D)$, o, o2)
#let jveval(o, e, v, o2) = llbcEval($cal(D)$, o, e, v, o2)
#let jvevalabort(o, e) = llbcEvalAbort($cal(D)$, o, e)
#let jvops(o, ops, vs, o2) = llbcEvalOps($cal(D)$, o, ops, vs, o2)
#let jvstmt(o, n, s, out) = llbcEvalStmt($cal(D)$, o, n, s, out)
#let jvblock = jvstmt
#let vstate = llbcState
#let jcallinit(o, f, ls, ts, ops, body, oe) = llbcCallInit($cal(D)$, o, f, ls, ts, ops, body, oe)

= Values and environments

LLBC defines the concrete semantics of a language with borrows.
All BC types $tau$ are used _only for layout_. As in BC (see the ⚠ convention of the BC grammar), the notations $alpha$, $beta$
(resp. $alpha^?$, $beta^?$), with or without decorations, designate free lifetimes
(resp. optional free lifetimes), except in the syntax for function pointer creation;
bound lifetimes only appear inside the BC types.
$v_(l i t)$ denotes the concrete value of the literal $l i t$;
$v_"lit"$ ranges over these values, with corresponding BC type $tau_"lit"$.

$
  v_"lit" ::= #kw("true") | #kw("false") | n : tau_"int"
$

$
  v ::=& &"               "& "values" \
    & v_"lit" && "literal" \
    & (#ov($v$)) && "tuple" \
    & #vml($ell$, $tau$) && "mutable loan (with layout of the loaned value)" \
    & #vmb($ell$, $v$) && "mutable borrow" \
    & #vcml($ell$, $tau$) && "cyclic mutable loan (with layout of the loaned value)" \
    & #vcmb($ell$, $tau$, $v$) && "cyclic mutable borrow (with layout of the full borrow)" \
    & #vrb($ell$, $tau$) && "reserved borrow (with payload layout)" \
    & #vcrb($ell$, $tau$) && "cyclic reserved borrow (with payload layout)" \
    & #vrl($ell$, $v$, $tau$) && "reserved loan (with future layout)" \
    & #vcrl($ell$, $tau$, $v_c$) && "cyclic reserved loan (with future layout)" \
    & #vsl($ell$, $v$) && "shared loan" \
    & #vsb($ell$, $tau$) && "shared borrow (with layout of the borrowed value)" \
    & #vbox($id_"box"$, $v$) && "box" \
    & #vadt($Tau$, $n$, $#ov($tau$)$, $#ov($v$)$) && "ADT" \
    & #vbot($tau$) && "bottom (with layout)" \
    & #vfnptr($f$, $#ov($tau$)$) && "function pointer (with its type arguments)" \
  id_"box" &&& "box identifier"
$
$
  b ::=& x | \_ \
  Omega ::=& [] | (b |-> v) :: Omega | #eframe :: Omega
$

ADTs carry a constructor index $n$ and receive type arguments but no lifetime arguments.
Similarly, function pointers store the function and its type arguments, but no lifetime arguments.

Environment positions count list elements, including frames. $#elookup($Omega$, $i$) = v$
requires a binding at position $i$. Named lookup is restricted to the current
frame, while physical path access may reach any frame.
Anonymous bindings retain overwritten values.
All field indices are zero-based and must be in bounds.
Notation $b |-> v, Omega$ is an abbreviation for
$(b |-> v) :: Omega$.
$#ebindings($Omega$)$ is the list of the bindings $(b |-> v)$ of $Omega$, with
the frame markers removed, and $#ecurframe($Omega$)$ is the current frame: the
prefix of $Omega$ up to (excluding) its first frame marker.

Places, operands, rvalues, statements, blocks and declarations reuse the BC
syntax: we preserve type arguments as layout information. We also preserve
the lifetime annotations though they have no semantic meaning.

Boxes are uniquely identified. Note that we do not need this to define the
semantics of LLBC, but only for the simulation proof with PL.
We define the set $#boxesOf($v$)$ of box identifiers used in $v$; we lift this
function to environments:
$
  #boxesOf($#vbox($id_"box"$, $v$)$) &:= {id_"box"} union #boxesOf($v$) \
  #boxesOf($(#ov($v_i$))$) &:= union_i #boxesOf($v_i$) \
  #boxesOf($#vadt($Tau$, $n$, $#ov($tau$)$, $#ov($v_i$)$)$)
    &:= union_i #boxesOf($v_i$) \
  #boxesOf($#vmb($ell$, $v$)$) &:= #boxesOf($v$) \
  #boxesOf($#vcmb($ell$, $tau$, $v$)$) &:= #boxesOf($v$) \
  #boxesOf($#vrl($ell$, $v$, $tau$)$) &:= #boxesOf($v$) \
  #boxesOf($#vcrl($ell$, $tau$, $v$)$) &:= #boxesOf($v$) \
  #boxesOf($#vsl($ell$, $v$)$) &:= #boxesOf($v$) \
  #boxesOf($v$) &:= emptyset quad ("otherwise") \
  #boxesOf($Omega$) &:= union_((b, v) in #ebindings($Omega$)) #boxesOf($v$)
$

== Layout

The $#layout($v$)$ function computes the layout of an LLBC value (the layout
is a BC type - the lifetimes are present but do not carry any information).
We note `'_` for the erased lifetime - in practice any lifetime (for instance,
can be $emptyset$) - that we use whenever we need to
insert a lifetime. For instance, in the ADT case, we use notation
$#erased-args($T_d$)$ to denote the fact that we're introducing one
erased lifetime per lifetime parameter.

$
  #layout($v_"lit"$) &:= tau_"lit" \
  #layout($(#ov($v$))$) &:= (#ov($#layout($v$)$)) \
  #layout($#vml($ell$, $tau$)$) &:= tau \
  #layout($#vmb($ell$, $v$)$)
    &:= #tmutb($#lerased$, $#layout($v$)$, $#layout($v$)$) \
  #layout($#vcml($ell$, $tau$)$) &:= tau \
  #layout($#vcmb($ell$, $tau$, $v$)$) &:= tau \
  #layout($#vrb($ell$, $tau$)$)
    &:= #tmutb($#lerased$, $tau$, $tau$) \
  #layout($#vcrb($ell$, $tau$)$)
    &:= #tmutb($#lerased$, $tau$, $tau$) \
  #layout($#vrl($ell$, $v$, $tau$)$) &:= tau \
  #layout($#vcrl($ell$, $tau$, $v_c$)$) &:= tau \
  #layout($#vsl($ell$, $v$)$) &:= #layout($v$) \
  #layout($#vsb($ell$, $tau$)$) &:= #tshrb($#lerased$, $tau$) \
  #layout($#vbox($id_"box"$, $v$)$) &:= #tbox($(#layout($v$))$) \
  #layout($#vadt($Tau$, $n$, $#ov($tau$)$, $#ov($v$)$)$)
    &:= #tadt($Tau$, $#erased-args($T_d$)$, $#ov($tau$)$)
      quad ("where" #dlookup($cal(D)$, $Tau$) = T_d) \
  #layout($#vbot($tau$)$) &:= tau \
  #layout($#vfnptr($f$, $#ov($tau$)$)$)
    &:= #tfnsig($cal(D)$, $f$, $#erased-args($f_d$)$, $#erased-args($f_d$)$, $#ov($tau$)$)
      quad ("where" #dlookup($cal(D)$, $f$) = f_d)
$

Layout comparisons use BC's `Compatibility` judgement $cal(D) tack.r tau ~ tau'$.

= Conversion from #llbca to LLBC

The relation $#toLLBC($v$, $w$)$ preserves the concrete values while erasing
the type annotations (type annotations in LLBC are only used for layout,
so when an LLBC value needs a BC type we allow picking any layout compatible type).
The function $sigma_Delta$ substitutes $Delta[a]$ for each type variable $a$
in the type annotation while leaving lifetimes unchanged.
Type variables outside the domain of $Delta$ are left unchanged. The type arguments of a function pointer are converted up to lifetimes
($#kw("erase") (tau)$ replaces all the free lifetimes of $tau$ with $emptyset$)
(and not up to compatibility, as for ADTs), because they are substituted in the
body of the function when calling it.
For simulation, $sigma_Delta$ instantiates free type variables in the shared
statement or block before LLBC evaluation; this is ordinary substitution, not
a conversion of program syntax by `toLLBC`.
When doing the conversion, we allow choosing box identifiers arbitrarily
(in practice LLBC executions preserve the invariant that box identifiers are unique).

#figure(
  grid(
    columns: 1,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ToLLBC-Literal],
      $$,
      $#toLLBC($#avliteral($#kw("transparent")$, $l i t$, symbol: $(s, #kw("vis"))^?$)$, $v_(l i t)$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-Var],
      $#toLLBC($v$, $w$)$,
      $#toLLBC($#avvar($a$, $v$)$, $w$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-FnPtr],
      $forall j. thin #kw("erase") (tau'_j) = #kw("erase") (#inst($tau_j$))$,
      $#toLLBC($#avfnptr($f$, $#ov($tau_j$)$, $tau_"fn"$, $tau_("fn",0)$)$,
        $#vfnptr($f$, $#ov($tau'_j$)$)$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-Tuple],
      $#ov($v_i$).#kw("length") = #ov($w_i$).#kw("length")$,
      $forall i. quad #toLLBC($v_i$, $w_i$)$,
      $#toLLBC($(#ov($v_i$))$, $(#ov($w_i$))$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-MutableLoan],
      $#jcompat($cal(D)$, $#inst($tau_f$)$, $tau$)$,
      $#toLLBC($#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$,
        $#vml($ell$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-MutableBorrow],
      $#toLLBC($v_c$, $w_c$)$,
      $#toLLBC($#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v_c$)$,
        $#vmb($ell$, $w_c$)$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-PinnedMutableBorrow],
      $#toLLBC($v_c$, $w_c$)$,
      $#toLLBC($#avpmb($ell$, $alpha_0$, $beta^?$, $tau_(p,0)$, $tau_p$, $tau_c$, $v_c$)$,
        $#vmb($ell$, $w_c$)$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-DeadMutableBorrow-None],
      $#jcompat($cal(D)$, $#inst($#tmutb($alpha^?$, $tau_p$, $tau_c$)$)$, $tau$)$,
      $#toLLBC($#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#pnone$)$, $#vbot($tau$)$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-DeadMutableBorrow-Some],
      $#toLLBC($v$, $w$)$,
      $#toLLBC($#avdmb($alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $#psome($v$)$)$, $w$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-CyclicMutableLoan],
      $#jcompat($cal(D)$, $#inst($tau_f$)$, $tau$)$,
      $#toLLBC($#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$,
        $#vcml($ell$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-CyclicMutableBorrow],
      $#jcompat($cal(D)$, $#inst($#tmutb($alpha^?$, $tau_p$, $tau_c$)$)$, $tau$)
        quad #toLLBC($v_c$, $w_c$)$,
      $#toLLBC($#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_(p,0)$, $tau_p$, $tau_(c,0)$, $tau_c$, $v_c$)$,
        $#vcmb($ell$, $tau$, $w_c$)$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-VirtualMutableLoan],
      $#toLLBC($v$, $w$)$,
      $#toLLBC($#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$, $w$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-FakeMutableLoan],
      $#toLLBC($v$, $w$)$,
      $#toLLBC($#avfml($alpha^?$, $v$)$, $w$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-SharedLoan],
      $#toLLBC($v$, $w$)$,
      $#toLLBC($#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$)$, $#vsl($ell$, $w$)$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-SharedBorrow],
      $#jcompat($cal(D)$, $#inst($tau$)$, $tau'$)$,
      $#toLLBC($#avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$,
        $#vsb($ell$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-DeadSharedBorrow-None],
      $#jcompat($cal(D)$, $#inst($#tshrb($alpha^?$, $tau$)$)$, $tau'$)$,
      $#toLLBC($#avdsb($alpha^?$, $tau_0$, $tau$, $#pnone$)$, $#vbot($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-DeadSharedBorrow-Some],
      $#toLLBC($v$, $w$)$,
      $#toLLBC($#avdsb($alpha^?$, $tau_0$, $tau$, $#psome($v$)$)$, $w$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-ReservedBorrow],
      $#jcompat($cal(D)$, $#inst($tau_p$)$, $tau$)$,
      $#toLLBC(
        $#avrb($#kw("res")$, $ell$, $alpha_0$, $alpha$, $tau_p$, $tau_s$,
          $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$)$,
        $#vrb($ell$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-ActivatedReservedBorrow],
      $#toLLBC($v_b$, $w$)$,
      $#toLLBC(
        $#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)$, $w$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-CyclicReservedBorrow],
      $#jcompat($cal(D)$, $#inst($tau_p$)$, $tau$)$,
      $#toLLBC($#avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$)$, $#vcrb($ell$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-ReservedLoan],
      $#toLLBC($v_c$, $w_c$)
        quad #jcompat($cal(D)$, $#inst($tau_f$)$, $tau$)$,
      $#toLLBC(
        $#avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
          $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$,
        $#vrl($ell$, $w_c$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-ActivatedReservedLoan],
      $#toLLBC($v_l$, $w$)$,
      $#toLLBC(
        $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$)$, $w$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-CyclicReservedLoan],
      $#toLLBC($v_c$, $w_c$)
        quad #jcompat($cal(D)$, $#inst($tau_f$)$, $tau$)$,
      $#toLLBC(
        $#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$,
        $#vcrl($ell$, $tau$, $w_c$)$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-Box],
      $#toLLBC($v$, $w$)$,
      $#toLLBC($#avbox($v$)$, $#vbox($id_"box"$, $w$)$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-Adt],
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad #ov($v_k$).#kw("length") = #ov($w_k$).#kw("length")$,
      $forall j. quad #jcompat($cal(D)$, $#inst($tau_j$)$, $tau'_j$)
        quad forall k. quad #toLLBC($v_k$, $w_k$)$,
      $#toLLBC($#avadt($Tau$, $n$, $#kw("cons")$, $(#ov($alpha^?$), theta_0)^?$,
        $#ov($tau_j$)$, $#ov($v_k$)$, $#ov($eta$)$, $zeta^?$, $phi$)$,
        $#vadt($Tau$, $n$, $#ov($tau'_j$)$, $#ov($w_k$)$)$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-Variants],
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad #ov($v_k$).#kw("length") = #ov($w_k$).#kw("length")$,
      $forall j. quad #jcompat($cal(D)$, $#inst($tau_j$)$, $tau'_j$)
        quad forall k. quad #toLLBC($v_k$, $w_k$)$,
      $#toLLBC($#avvariants($Tau$, $n$, $#ov($tau_j$)$, $#ov($v_k$)$, $V$)$,
        $#vadt($Tau$, $n$, $#ov($tau'_j$)$, $#ov($w_k$)$)$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-Bottom-None],
      $#jcompat($cal(D)$, $#inst($tau$)$, $tau'$)$,
      $#toLLBC($#avbot($#pnone$, $tau$)$, $#vbot($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-Bottom-Some],
      $#toLLBC($v$, $w$)$,
      $#toLLBC($#avbot($#psome($v$)$, $tau$)$, $w$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-IfThenElse],
      $#toLLBC($v$, $w$)$,
      $#toLLBC($#avite($s$, $b$, $v$, $tau_(i,0)$, $tau$)$, $w$)$,
    ) $,
  ),
  caption: [Conversion from #llbca values to LLBC],
)

#v(1em)
We lift the relation to environments pointwise:

#figure(
  grid(
    columns: 2,
    column-gutter: 1em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ToLLBC-Env-Empty],
      $$,
      $#toLLBC($[]$, $[]$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-Env-Frame],
      $#toLLBC($Omega_r$, $Omega_l$)$,
      $#toLLBC($(#eframe :: Omega_r)$, $(#eframe :: Omega_l)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ToLLBC-Env-Binding],
      $#toLLBC($v$, $w$) quad #toLLBC($Omega_r$, $Omega_l$)$,
      $#toLLBC($((b |-> v) :: Omega_r)$, $((b |-> w) :: Omega_l)$)$,
    ) $),
  ),
  caption: [Conversion from #llbca environments to LLBC],
)

= Path access (read/write)

$
  P ::= #pempty | * :: P | .i :: P | #pconsfield($Tau$, $n$, $f$) :: P \
  Pi ::= #pempty | * :: Pi | .f :: Pi | #ploan :: Pi | #pcycle :: Pi \
  pi ::= (i, Pi)
$

Paths never jump: $#ploan$ enters SL, RL, or CRL, and $#pcycle$ enters CMB,
while no path allows jumping through SB, CML, or CRB. We write
$#tpath($i$, $Pi$) pconcat Pi' := #tpath($i$, $Pi pconcat Pi'$)$ and
$(x, P) pconcat P' := (x, P pconcat P')$.

#figure(
  grid(
    columns: 2,
    column-gutter: 1em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Read-Base],
      $#elookup($Omega$, $i$) = v quad #jreadty($v$, $Pi$, $w$)$,
      $#jread($Omega$, $#tpath($i$, $Pi$)$, $w$)$,
    ) $,
    $ #nrule(
      name: [Read-Empty],
      $$,
      $#jreadty($v$, $#pempty$, $v$)$,
    ) $,
    $ #nrule(
      name: [Read-DerefBox],
      $#jreadty($v$, $Pi$, $w$)$,
      $#jreadty($(#vbox($id_"box"$, $v$))$, $* :: Pi$, $w$)$,
    ) $,
    $ #nrule(
      name: [Read-MutableBorrow],
      $#jreadty($v$, $Pi$, $w$)$,
      $#jreadty($(#vmb($ell$, $v$))$, $* :: Pi$, $w$)$,
    ) $,
    $ #nrule(
      name: [Read-SharedLoan],
      $#jreadty($v$, $Pi$, $w$)$,
      $#jreadty($(#vsl($ell$, $v$))$, $#ploan :: Pi$, $w$)$,
    ) $,
    $ #nrule(
      name: [Read-CyclicMutableBorrow],
      $#jreadty($v$, $Pi$, $w$)$,
      $#jreadty($(#vcmb($ell$, $tau$, $v$))$, $#pcycle :: Pi$, $w$)$,
    ) $,
    $ #nrule(
      name: [Read-ReservedLoan],
      $#jreadty($v$, $Pi$, $w$)$,
      $#jreadty($#vrl($ell$, $v$, $tau$)$, $#ploan :: Pi$, $w$)$,
    ) $,
    $ #nrule(
      name: [Read-CyclicReservedLoan],
      $#jreadty($v_c$, $Pi$, $w$)$,
      $#jreadty($#vcrl($ell$, $tau$, $v_c$)$,
        $#ploan :: Pi$, $w$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldTuple],
      $#jreadty($v_f$, $Pi$, $w$)$,
      $#jreadty($(#ov($v_f$))$, $.f :: Pi$, $w$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldAdt],
      $#jreadty($v_f$, $Pi$, $w$)$,
      $#jreadty($(#vadt($Tau$, $n$, $#ov($tau$)$, $#ov($v_f$)$))$,
        $.f :: Pi$, $w$)$,
    ) $,
  ),
  caption: [LLBC read rules],
)

#figure(
  grid(
    columns: 2,
    column-gutter: 1em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Write-Base],
      $#elookup($Omega$, $i$) = v quad #jwritety($v$, $Pi$, $w$, $v'$)$,
      $#jwrite($Omega$, $#tpath($i$, $Pi$)$, $w$, $#eupdate($Omega$, $i$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [Write-Empty],
      $$,
      $#jwritety($v$, $#pempty$, $w$, $w$)$,
    ) $,
    $ #nrule(
      name: [Write-DerefBox],
      $#jwritety($v$, $Pi$, $w$, $v'$)$,
      $#jwritety($(#vbox($id_"box"$, $v$))$, $* :: Pi$, $w$,
        $#vbox($id_"box"$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [Write-MutableBorrow],
      $#jwritety($v$, $Pi$, $w$, $v'$)$,
      $#jwritety($(#vmb($ell$, $v$))$, $* :: Pi$, $w$, $#vmb($ell$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [Write-SharedLoan],
      $#jwritety($v$, $Pi$, $w$, $v'$)$,
      $#jwritety($(#vsl($ell$, $v$))$, $#ploan :: Pi$, $w$, $#vsl($ell$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [Write-CyclicMutableBorrow],
      $#jwritety($v$, $Pi$, $w$, $v'$)$,
      $#jwritety($(#vcmb($ell$, $tau$, $v$))$, $#pcycle :: Pi$, $w$,
        $#vcmb($ell$, $tau$, $v'$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Write-ReservedLoan],
      $#jwritety($v$, $Pi$, $w$, $v'$)$,
      $#jwritety($#vrl($ell$, $v$, $tau$)$, $#ploan :: Pi$, $w$,
        $#vrl($ell$, $v'$, $tau$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Write-CyclicReservedLoan],
      $#jwritety($v_c$, $Pi$, $w$, $v'_c$)$,
      $#jwritety($#vcrl($ell$, $tau$, $v_c$)$,
        $#ploan :: Pi$, $w$, $#vcrl($ell$, $tau$, $v'_c$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Write-FieldTuple],
      $#jwritety($v_f$, $Pi$, $w$, $v'$)$,
      $#jwritety($(#ov($v_f$))$, $.f :: Pi$, $w$, $(#ov($v_f$) [f := v'])$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Write-FieldAdt],
      $#jwritety($v_f$, $Pi$, $w$, $v'$)$,
      $#jwritety($(#vadt($Tau$, $n$, $#ov($tau$)$, $#ov($v_f$)$))$,
        $.f :: Pi$, $w$,
        $#vadt($Tau$, $n$, $#ov($tau$)$, $(#ov($v_f$) [f := v'])$)$)$,
    ) $),
  ),
  caption: [LLBC write rules],
)

= Place evaluation

$k in {#kmut, #kimmut, #knoshrderef, #kderefllbc}$ (#kderefllbc is used by reborrows).
Only #kimmut and #kderefllbc may dereference an SB. CML redirects to the payload of its
matching CMB; a CMB itself is an ended borrow and cannot be dereferenced.
RL permits traversal with any capability; RB must be activated to be
dereferenced. CRB redirects to its matching CRL's payload.
A CRL can not be traversed (it is essentially a mutable loan).

#figure(
  grid(
    columns: 2,
    column-gutter: 1em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Place-Base],
      $#ecurfindpos($Omega$, $x$) = i quad #elookup($Omega$, $i$) = v$,
      $#jvplace($Omega$, $#tpath($i$, $#pempty$)$, $v$, $P$, $k$, $w$, $pi$)$,
      $#jplace($Omega$, $(x, P)$, $k$, $w$, $pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Base],
      $$,
      $#jvplace($Omega$, $pi$, $v$, $#pempty$, $k$, $v$, $pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Deref-Box],
      $#jvplace($Omega$, $pi pconcat [*]$, $v$, $P$, $k$, $w$, $pi'$)$,
      $#jvplace($Omega$, $pi$, $(#vbox($id_"box"$, $v$))$, $* :: P$, $k$, $w$, $pi'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Deref-MutableBorrow],
      $#jvplace($Omega$, $pi pconcat [*]$, $v$, $P$, $k$, $w$, $pi'$)$,
      $#jvplace($Omega$, $pi$, $(#vmb($ell$, $v$))$, $* :: P$,
        $k$, $w$, $pi'$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [PlaceProj-Deref-SharedBorrow],
      $k in {#kimmut, #kderefllbc}
        quad #jread($Omega$, $pi_l$, $#vsl($ell$, $v_l$)$)$,
      $#jvplace($Omega$, $pi_l pconcat [ploan]$, $v_l$,
        $P$, $k$, $w$, $pi'$)$,
      $#jvplace($Omega$, $pi$, $(#vsb($ell$, $tau$))$, $* :: P$,
        $k$, $w$, $pi'$)$,
    ) $),
    $ #nrule(
      name: [PlaceProj-Enter-SharedLoan],
      $k != #kmut$,
      $#jvplace($Omega$, $pi pconcat [ploan]$, $v$, $P$, $k$, $w$, $pi'$)$,
      $#jvplace($Omega$, $pi$, $(#vsl($ell$, $v$))$, $P$, $k$, $w$, $pi'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-CyclicMutableLoan],
      $#jread($Omega$, $pi_b$, $#vcmb($ell$, $tau_b$, $v$)$)$,
      $#jvplace($Omega$, $pi_b pconcat [pcycle]$, $v$, $P$, $k$, $w$, $pi'$)$,
      $#jvplace($Omega$, $pi$, $(#vcml($ell$, $tau_l$))$, $P$,
        $k$, $w$, $pi'$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [PlaceProj-CyclicReservedBorrow],
      $#jread($Omega$, $pi_l$, $#vcrl($ell$, $tau_f$, $v_c$)$)$,
      $#jvplace($Omega$, $pi_l pconcat [ploan]$, $v_c$,
        $P$, $k$, $w$, $pi'$)$,
      $#jvplace($Omega$, $pi$, $#vcrb($ell$, $tau$)$,
        $* :: P$, $k$, $w$, $pi'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [PlaceProj-Enter-ReservedLoan],
      $#jvplace($Omega$, $pi pconcat [ploan]$, $v$, $P$, $k$, $w$, $pi'$)$,
      $#jvplace($Omega$, $pi$, $#vrl($ell$, $v$, $tau$)$,
        $P$, $k$, $w$, $pi'$)$,
    ) $),
    $ #nrule(
      name: [PlaceProj-Field-Tuple],
      $#jvplace($Omega$, $pi pconcat [.i]$, $v_i$, $P$, $k$, $w$, $pi'$)$,
      $#jvplace($Omega$, $pi$, $(#ov($v_i$))$, $.i :: P$, $k$, $w$, $pi'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Field-Adt],
      $#jvplace($Omega$, $pi pconcat [.f]$, $v_f$, $P$, $k$, $w$, $pi'$)$,
      $#jvplace($Omega$, $pi$,
        $(#vadt($Tau$, $n$, $#ov($tau$)$, $#ov($v_f$)$))$,
        $#pconsfield($Tau$, $n$, $f$) :: P$, $k$, $w$, $pi'$)$,
    ) $,
  ),
  caption: [LLBC place evaluation rules],
)

= Overwritable values and subtyping

For an LLBC value, environment, or collection of values, #kw("loans_of")
collects all loan identifiers, including those stored in borrows.
We also define $#pnosharedborrow($Omega$, $ell$)$, which states
that there exists no shared borrows for $ell$ in $Omega$:
$
  #pnosharedborrow($Omega$, $ell$) :=
    forall pi thin tau, thin
      not (#jread($Omega$, $pi$, $#vsb($ell$, $tau$)$))
$

== Overwritable values <sec-llbc-overwritable>

We introduce the predicate $#poverwritable($Omega$, $v$)$, which states that
we can overwrite a value $v$. In practice, we check that the value does not
contain outer mutable or reserved loans (including their cyclic forms), or
outer shared loans that have corresponding borrows.

#grid(
  columns: (auto, auto, 1fr),
  column-gutter: 0.5em,
  row-gutter: 0.9em,
  align: top,
  [$#poverwritable($Omega$, $v_"lit"$)$], [$::=$], [$#kw("true")$],
  [$#poverwritable($Omega$, $#vbot($tau$)$)$], [$::=$], [$#kw("true")$],
  [$#poverwritable($Omega$, $#vfnptr($f$, $#ov($tau$)$)$)$], [$::=$], [$#kw("true")$],
  [$#poverwritable($Omega$, $(#ov($v_i$))$)$], [$::=$],
    [$forall i, #poverwritable($Omega$, $v_i$)$],
  [$#poverwritable($Omega$, $#vadt($Tau$, $n$, $#ov($tau$)$, $#ov($v_i$)$)$)$], [$::=$],
    [$forall i, #poverwritable($Omega$, $v_i$)$],
  [$#poverwritable($Omega$, $#vbox($id_"box"$, $v$)$)$], [$::=$],
    [$#kw("true")$],
  [$#poverwritable($Omega$, $#vmb($ell$, $v$)$)$], [$::=$], [$#kw("true")$],
  [$#poverwritable($Omega$, $#vsb($ell$, $tau$)$)$], [$::=$], [$#kw("true")$],
  [$#poverwritable($Omega$, $#vcmb($ell$, $tau$, $v$)$)$], [$::=$], [$#kw("true")$],
  [$#poverwritable($Omega$, $#vml($ell$, $tau$)$)$], [$::=$], [$#kw("false")$],
  [$#poverwritable($Omega$, $#vcml($ell$, $tau$)$)$], [$::=$], [$#kw("false")$],
  [$#poverwritable($Omega$, $#vrb($ell$, $tau$)$)$], [$::=$], [$#kw("true")$],
  [$#poverwritable($Omega$, $#vcrb($ell$, $tau$)$)$], [$::=$], [$#kw("true")$],
  [$#poverwritable($Omega$, $#vrl($ell$, $v$, $tau$)$)$], [$::=$], [$#kw("false")$],
  [$#poverwritable($Omega$, $#vcrl($ell$, $tau$, $v_c$)$)$],
    [$::=$], [$#kw("false")$],
  [$#poverwritable($Omega$, $#vsl($ell$, $v$)$)$], [$::=$],
    [
      $#pnosharedborrow($Omega$, $ell$)$
      #linebreak()
      $quad and #poverwritable($Omega$, $v$)$
    ],
)

== Subtyping

We introduce a subtyping judgement $#jvsub($Lambda$, $v$, $v'$)$.
In practice, this judgement can only remove shared loans, or introduce fresh
shared loans.
The $Lambda$ set of loan identifiers keeps track of the identifiers used elsewhere,
to ensure freshness.
Freshness is checked against $Lambda$ and the source value.

#figure(
  grid(
    columns: 2,
    column-gutter: 1em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Subtype-Refl],
      $$,
      $#jvsub($Lambda$, $v$, $v$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Trans],
      $#jvsub($Lambda$, $v_0$, $v_1$)
        quad #jvsub($Lambda union loansOf(v_0)$, $v_1$, $v_2$)$,
      $#jvsub($Lambda$, $v_0$, $v_2$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableBorrow],
      $#jvsub($Lambda union {ell}$, $v$, $v'$)$,
      $#jvsub($Lambda$, $#vmb($ell$, $v$)$, $#vmb($ell$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Box],
      $#jvsub($Lambda$, $v$, $v'$)$,
      $#jvsub($Lambda$, $#vbox($id_"box"$, $v$)$, $#vbox($id_"box"$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan],
      $#jvsub($Lambda union {ell}$, $v$, $v'$)$,
      $#jvsub($Lambda$, $#vsl($ell$, $v$)$, $#vsl($ell$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Left],
      $#jvsub($Lambda union {ell}$, $v$, $v'$)$,
      $#jvsub($Lambda$, $#vsl($ell$, $v$)$, $v'$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-ReservedLoan],
      $#jvsub($Lambda union {ell}$, $v$, $v'$)$,
      $#jvsub($Lambda$, $#vrl($ell$, $v$, $tau$)$,
        $#vrl($ell$, $v'$, $tau$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-SharedLoan-Right],
      $ell in.not Lambda union loansOf(v)
        quad #jvsub($Lambda union {ell}$, $v$, $v'$)$,
      $#jvsub($Lambda$, $v$, $#vsl($ell$, $v'$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-Tuple],
      $m = #ov($v_k$).#kw("length") = #ov($v'_k$).#kw("length")$,
      $forall k < m. quad #jvsub(
        $Lambda union loansOf({v_j | j != k})
          union loansOf({v'_j | j < k})$, $v_k$, $v'_k$)$,
      $#jvsub($Lambda$, $(#ov($v_k$))$, $(#ov($v'_k$))$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-Adt],
      $m = #ov($v_k$).#kw("length") = #ov($v'_k$).#kw("length")$,
      $forall k < m. quad #jvsub(
        $Lambda union loansOf({v_j | j != k})
          union loansOf({v'_j | j < k})$, $v_k$, $v'_k$)$,
      $#jvsub($Lambda$,
        $#vadt($Tau$, $n$, $#ov($tau$)$, $#ov($v_k$)$)$,
        $#vadt($Tau$, $n$, $#ov($tau$)$, $#ov($v'_k$)$)$)$,
    ) $),
  ),
  caption: [LLBC subtyping rules],
)

= Copy and moveability

#figure(
  grid(
    columns: 2,
    column-gutter: 1em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Copy-Literal],
      $$,
      $#jvcopy($v_"lit"$, $v_"lit"$)$,
    ) $,
    $ #nrule(
      name: [Copy-SharedBorrow],
      $#jcompat($cal(D)$, $tau$, $tau'$)$,
      $#jvcopy($#vsb($ell$, $tau$)$, $#vsb($ell$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Copy-Tuple],
      $forall i. quad #jvcopy($v_i$, $v'_i$)$,
      $#jvcopy($(#ov($v_i$))$, $(#ov($v'_i$))$)$,
    ) $,
    $ #nrule(
      name: [Copy-SharedLoan],
      $#jvcopy($v$, $v'$)$,
      $#jvcopy($#vsl($ell$, $v$)$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Copy-FnPtr],
      $$,
      $#jvcopy($#vfnptr($f$, $#ov($tau$)$)$, $#vfnptr($f$, $#ov($tau$)$)$)$,
    ) $,
    $ #nrule(
      name: [Copy-Adt],
      $forall i. quad #jvcopy($v_i$, $v'_i$)$,
      $#jvcopy($#vadt($Tau$, $n$, $#ov($tau$)$, $#ov($v_i$)$)$,
        $#vadt($Tau$, $n$, $#ov($tau$)$, $#ov($v'_i$)$)$)$,
    ) $,
  ),
  caption: [LLBC copy rules],
)

Mutable loans can not be moved unless they are behind a box or a borrow.
A shared loan can also be moved when it has no corresponding shared borrows.
For CML we check whether the value in the corresponding CMB is moveable (note that
we replace the current CML with $bot$ before checking the CMB to avoid cycles).
RB and CRB are moveable like MB, while RL and CRL are not moveable, like ML.

#figure(
  grid(
    columns: 2,
    column-gutter: 1em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Moveable-Literal],
      $$,
      $#jvmove($Omega$, $v_"lit"$)$,
    ) $,
    $ #nrule(
      name: [Moveable-Tuple],
      $forall i. quad #jvmove($Omega$, $v_i$)$,
      $#jvmove($Omega$, $(#ov($v_i$))$)$,
    ) $,
    $ #nrule(
      name: [Moveable-Adt],
      $forall i. quad #jvmove($Omega$, $v_i$)$,
      $#jvmove($Omega$, $#vadt($Tau$, $n$, $#ov($tau$)$, $#ov($v_i$)$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-MutableBorrow],
      $$,
      $#jvmove($Omega$, $#vmb($ell$, $v$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-CyclicMutableBorrow],
      $$,
      $#jvmove($Omega$, $#vcmb($ell$, $tau$, $v$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-SharedBorrow],
      $$,
      $#jvmove($Omega$, $#vsb($ell$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-Box],
      $$,
      $#jvmove($Omega$, $#vbox($id_"box"$, $v$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-Bottom],
      $$,
      $#jvmove($Omega$, $#vbot($tau$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-ReservedBorrow],
      $$,
      $#jvmove($Omega$, $#vrb($ell$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-SharedLoan],
      $#pnosharedborrow($Omega$, $ell$) quad #jvmove($Omega$, $v$)$,
      $#jvmove($Omega$, $#vsl($ell$, $v$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Moveable-CyclicMutableLoan],
      $#jread($Omega$, $pi_l$, $#vcml($ell$, $tau$)$)
        quad #jwrite($Omega$, $pi_l$, $#vbot($tau$)$, $Omega'$)$,
      $#jread($Omega'$, $pi_b$, $#vcmb($ell$, $tau_b$, $v$)$)
        quad #jvmove($Omega'$, $v$)$,
      $#jvmove($Omega$, $#vcml($ell$, $tau$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Moveable-CyclicReservedBorrow],
      $$,
      $#jvmove($Omega$, $#vcrb($ell$, $tau$)$)$,
    ) $),
    $ #nrule(
      name: [Moveable-FnPtr],
      $$,
      $#jvmove($Omega$, $#vfnptr($f$, $#ov($tau$)$)$)$,
    ) $,
  ),
  caption: [LLBC moveability rules],
)



= Operand and rvalue evaluation

Operand lists are evaluated left to right; we temporarily store the intermediate
results in anonymous bindings.

#figure(
  grid(
    columns: 1,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Ops-Eval],
      $Omega_0 = Omega quad m = #ov($o p_k$).#kw("length")$,
      $forall k < m. quad #jveval(
        $(\_ |-> v_(k-1), ..., \_ |-> v_0, Omega_k)$, $o p_k$, $v_k$,
        $(\_ |-> v_(k-1), ..., \_ |-> v_0, Omega_(k+1))$)$,
      $#jvops($Omega$, $(o p_0, ..., o p_(m-1))$,
        $(v_0, ..., v_(m-1))$, $Omega_m$)$,
    ) $,
    $ #nrule(
      name: [Op-Move],
      $#jplace($Omega$, $p$, $#kmut$, $v$, $pi$)
        quad #jvmove($Omega$, $v$)$,
      $#jcompat($cal(D)$, $#layout($v$)$, $tau_"bot"$)
        quad #jwrite($Omega$, $pi$, $#vbot($tau_"bot"$)$, $Omega'$)$,
      $#jveval($Omega$, $#emove($p$)$, $v$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Op-Copy],
      $#jplace($Omega$, $p$, $#kimmut$, $v$, $pi$) quad #jvcopy($v$, $v'$)$,
      $#jveval($Omega$, $#ecopy($p$)$, $v'$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Op-Literal],
      $$,
      $#jveval($Omega$, $v_(l i t)$, $v_(l i t)$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Op-Tuple],
      $#jvops($Omega$, $(#ov($o p$))$, $(#ov($v$))$, $Omega'$)$,
      $#jveval($Omega$, $(#ov($o p$))$, $(#ov($v$))$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Op-Cons],
      $#dlookup($cal(D)$, $Tau$) = T_d
        quad n < #dfield($T_d$, "constructors").#kw("length")$,
      $#ov($tau_j$).#kw("length") = #dfield($T_d$, "typeVars").#kw("length")$,
      $#jvops($Omega$, $(#ov($o p$))$, $(#ov($v_k$))$, $Omega'$)
        quad #ov($v_k$).#kw("length") = #dcons($T_d$, $n$).#kw("fields").#kw("length")$,
      $#ov($tau_k^"f"$) = #dfieldtypes($T_d$, $n$, $#ov($emptyset$)$, $#ov($tau_j$)$)
        quad forall k. quad cal(D) tack.r #layout($v_k$) ~ tau_k^"f"$,
      $#jveval($Omega$, $#ocons($Tau$, $n$, $#ov($tau_j$)$, $#ov($o p$)$)$,
        $#vadt($Tau$, $n$, $#ov($tau_j$)$, $#ov($v_k$)$)$, $Omega'$)$,
    ) $,
  ),
  caption: [LLBC operand evaluation rules],
)

Operands are also rvalues. Rvalue evaluation may also give back #oabort.

#figure(
  grid(
    columns: 1,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Rv-MutableBorrow],
      $#jplace($Omega$, $p$, $#kmut$, $v$, $pi$) quad ell in.not Omega$,
      $#jcompat($cal(D)$, $#layout($v$)$, $tau$)
        quad #jwrite($Omega$, $pi$, $#vml($ell$, $tau$)$, $Omega'$)$,
      $#jveval($Omega$, $#embrw($p$)$, $#vmb($ell$, $v$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-ReservedBorrow],
      $#jplace($Omega$, $p$, $#kmut$, $v$, $pi$) quad ell in.not Omega$,
      $#jcompat($cal(D)$, $#layout($v$)$, $tau$)
        quad #jwrite($Omega$, $pi$, $#vrl($ell$, $v$, $tau$)$, $Omega'$)$,
      $#jveval($Omega$, $#tpbrw($p$)$, $#vrb($ell$, $tau$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-SharedBorrow-Fresh],
      $#jplace($Omega$, $p$, $#knoshrderef$, $v$, $pi$) quad ell in.not Omega$,
      $#jcompat($cal(D)$, $#layout($v$)$, $tau$)$,
      $#jwrite($Omega$, $pi$, $#vsl($ell$, $v$)$, $Omega'$)$,
      $#jveval($Omega$, $#ebrw($p$)$,
        $#vsb($ell$, $tau$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-SharedBorrow-Borrow],
      $#jplace($Omega$, $p$, $#kimmut$, $#vsb($ell$, $tau_b$)$, $pi_b$)
        quad #jread($Omega$, $pi_l$, $#vsl($ell$, $v_l$)$)$,
      $#jvplace($Omega$, $pi_l pconcat [ploan]$, $v_l$,
        $P$, $#kderefllbc$, $v$, $pi$)$,
      $#jcompat($cal(D)$, $#layout($v$)$, $tau$)
        quad ell' in.not Omega$,
      $#jwrite($Omega$, $pi$, $#vsl($ell'$, $v$)$, $Omega'$)$,
      $#jveval($Omega$, $#ebrw($(p pconcat (* :: P))$)$,
        $#vsb($ell'$, $tau$)$,
        $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-SharedBorrow-Loan],
      $#jplace($Omega$, $p$, $#knoshrderef$, $#vsl($ell$, $v_l$)$, $pi_l$)$,
      $#jvplace($Omega$, $pi_l pconcat [ploan]$, $v_l$, $P$, $#kderefllbc$, $v$, $pi$)$,
      $#jcompat($cal(D)$, $#layout($v$)$, $tau$)
        quad ell' in.not Omega$,
      $#jwrite($Omega$, $pi$, $#vsl($ell'$, $v$)$, $Omega'$)$,
      $#jveval($Omega$, $#ebrw($(p pconcat P)$)$,
        $#vsb($ell'$, $tau$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-FnPtr],
      $#dlookup($cal(D)$, $f$) = f_d
        quad #ov($kappa$).#kw("length") = #dfield($f_d$, "lifetimes").#kw("length")
        quad #ov($tau$).#kw("length") = #dfield($f_d$, "typeVars").#kw("length")$,
      $#jveval($Omega$, $#efnptr($f$, $n$, $#ov($kappa$)$, $#ov($tau$)$)$,
        $#vfnptr($f$, $#ov($tau$)$)$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Rv-BoolNot],
      $#jveval($Omega$, $o p$, $b : #tbool$, $Omega'$)$,
      $#jveval($Omega$, $!o p$, $#vboolneg($b : #tbool$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-BinOp-Arith],
      $#jveval($Omega$, $o p_0$, $n : tau_"int"$, $Omega_1$)
        quad #jveval($Omega_1$, $o p_1$, $m : tau_"int"$, $Omega_2$)$,
      $not #varithabort($dot.o_"arith"$, $n : tau_"int"$, $m : tau_"int"$)$,
      $#jveval($Omega$, $o p_0 dot.o_"arith" o p_1$,
        $#varith($dot.o_"arith"$, $n : tau_"int"$, $m : tau_"int"$)$, $Omega_2$)$,
    ) $,
    $ #nrule(
      name: [Rv-BinOp-Abort],
      $#jveval($Omega$, $o p_0$, $n : tau_"int"$, $Omega_1$)
        quad #jveval($Omega_1$, $o p_1$, $m : tau_"int"$, $Omega_2$)$,
      $#varithabort($dot.o_"arith"$, $n : tau_"int"$, $m : tau_"int"$)$,
      $#jvevalabort($Omega$, $o p_0 dot.o_"arith" o p_1$)$,
    ) $,
    $ #nrule(
      name: [Rv-BinOp-Cmp],
      $#jveval($Omega$, $o p_0$, $n : tau_"int"$, $Omega_1$)
        quad #jveval($Omega_1$, $o p_1$, $m : tau_"int"$, $Omega_2$)$,
      $#jveval($Omega$, $o p_0 dot.o_"cmp" o p_1$,
        $#vcmp($dot.o_"cmp"$, $n : tau_"int"$, $m : tau_"int"$)$, $Omega_2$)$,
    ) $,
    $ #nrule(
      name: [Rv-BinOp-BoolCmp],
      $#jveval($Omega$, $o p_0$, $b : #tbool$, $Omega_1$)
        quad #jveval($Omega_1$, $o p_1$, $b' : #tbool$, $Omega_2$)$,
      $#jveval($Omega$, $o p_0 dot.o_"cmp" o p_1$,
        $#vcmp($dot.o_"cmp"$, $b : #tbool$, $b' : #tbool$)$, $Omega_2$)$,
    ) $,
    $ #nrule(
      name: [Rv-IntNot],
      $#jveval($Omega$, $o p$, $n : tau_"int"$, $Omega'$)$,
      $#jveval($Omega$, $!o p$, $#vintnot($n : tau_"int"$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-IntNeg],
      $#jveval($Omega$, $o p$, $n : tau_"int"$, $Omega'$) quad #psigned($tau_"int"$)$,
      $#jveval($Omega$, $-o p$, $#vneg($n : tau_"int"$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-BinOp-Bit],
      $#jveval($Omega$, $o p_0$, $n : tau_"int"$, $Omega_1$)
        quad #jveval($Omega_1$, $o p_1$, $m : tau_"int"$, $Omega_2$)$,
      $#jveval($Omega$, $o p_0 dot.o_"bit" o p_1$,
        $#vbit($dot.o_"bit"$, $n : tau_"int"$, $m : tau_"int"$)$, $Omega_2$)$,
    ) $,
    $ #nrule(
      name: [Rv-BinOp-BoolBit],
      $#jveval($Omega$, $o p_0$, $b : #tbool$, $Omega_1$)
        quad #jveval($Omega_1$, $o p_1$, $b' : #tbool$, $Omega_2$)$,
      $#jveval($Omega$, $o p_0 dot.o_"bit" o p_1$,
        $#vbit($dot.o_"bit"$, $b : #tbool$, $b' : #tbool$)$, $Omega_2$)$,
    ) $,
    $ #nrule(
      name: [Rv-BinOp-Shift],
      $#jveval($Omega$, $o p_0$, $n : tau_"int"$, $Omega_1$)
        quad #jveval($Omega_1$, $o p_1$, $m : tau'_"int"$, $Omega_2$)$,
      $#jveval($Omega$, $o p_0 dot.o_"shift" o p_1$,
        $#vshift($dot.o_"shift"$, $n : tau_"int"$, $m : tau'_"int"$)$, $Omega_2$)$,
    ) $,
    $ #nrule(
      name: [Rv-IntCast],
      $#jveval($Omega$, $o p$, $n : tau'_"int"$, $Omega'$)$,
      $#jveval($Omega$, $#ecast($o p$, $tau_"int"$)$,
        $#vcast($tau_"int"$, $n : tau'_"int"$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-BoolCast],
      $#jveval($Omega$, $o p$, $b : #tbool$, $Omega'$)$,
      $#jveval($Omega$, $#ecast($o p$, $tau_"int"$)$,
        $#vcast($tau_"int"$, $b : #tbool$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-New],
      $#jveval($Omega$, $o p$, $v$, $Omega'$)$,
      $id_"box" in.not #boxesOf($Omega'$) union #boxesOf($v$)$,
      $#jveval($Omega$, $#enew($o p$)$, $#vbox($id_"box"$, $v$)$, $Omega'$)$,
    ) $,
  ),
  caption: [LLBC rvalue evaluation rules],
)

Here $b : #tbool$, $b' : #tbool$ are boolean literals, $n : tau_"int"$, $m : tau_"int"$
are integer literals, and #raw("arith"), #raw("arith_abort"), #raw("cmp"), #raw("bit"),
#raw("not"), #raw("neg"), #raw("shift") and #raw("cast") are defined as in PL.

= Reorganization

For physical paths, $(i, Pi) prec.eq (j, Pi')$ means $i = j$ and $Pi$ is a
prefix of $Pi'$. Paths are disjoint when neither is a prefix of the other.

#figure(
  grid(
    columns: 2,
    column-gutter: 1em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Reorg-Refl],
      $$,
      $#jvreorg($Omega$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-Trans],
      $#jvreorg($Omega$, $Omega_1$)$,
      $#jvreorg($Omega_1$, $Omega'$)$,
      $#jvreorg($Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-SharedBorrow],
      $#jread($Omega$, $pi$, $#vsb($ell$, $tau$)$)$,
      $#jwrite($Omega$, $pi$, $#vbot($#tshrb($#lerased$, $tau$)$)$, $Omega'$)$,
      $#jvreorg($Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-SharedLoan],
      $#jread($Omega$, $pi$, $#vsl($ell$, $v$)$)$,
      $#jwrite($Omega$, $pi$, $v$, $Omega'$)$,
      $#jvreorg($Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-SharedLoan-Fresh],
      $#jread($Omega$, $pi$, $v$) quad ell in.not Omega$,
      $#jwrite($Omega$, $pi$, $#vsl($ell$, $v$)$, $Omega'$)$,
      $#jvreorg($Omega$, $Omega'$)$,
    ) $,
    [],
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Reorg-MutableBorrow],
      $#jread($Omega$, $pi_b$, $#vmb($ell$, $v$)$)
        quad #jread($Omega$, $pi_l$, $#vml($ell$, $tau_l$)$)
        quad #kw("disjoint") (pi_b, pi_l)$,
      $#jwrite($Omega$, $pi_b$, $#vbot($#layout($#vmb($ell$, $v$)$)$)$, $Omega_1$)
        quad #jwrite($Omega_1$, $pi_l$, $v$, $Omega'$)$,
      $#jvreorg($Omega$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Reorg-MutableBorrow-Cyclic],
      $#jread($Omega$, $pi_b$, $#vmb($ell$, $v$)$)
        quad #jreadty($v$, $Pi_l$, $#vml($ell$, $tau_l$)$)$,
      $#jwritety($v$, $Pi_l$, $#vcml($ell$, $tau_l$)$, $v'$)$,
      $#jwrite($Omega$, $pi_b$,
        $#vcmb($ell$, $#layout($#vmb($ell$, $v$)$)$, $v'$)$, $Omega'$)$,
      $#jvreorg($Omega$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Reorg-CyclicMutableBorrow-End],
      $#jread($Omega$, $pi_b$, $#vcmb($ell$, $tau_b$, $v$)$)
        quad #jread($Omega$, $pi_l$, $#vcml($ell$, $tau_l$)$)
        quad #kw("disjoint") (pi_b, pi_l)$,
      $#jwrite($Omega$, $pi_b$, $#vbot($tau_b$)$, $Omega_1$)
        quad #jwrite($Omega_1$, $pi_l$, $v$, $Omega'$)$,
      $#jvreorg($Omega$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Reorg-ReservedBorrow],
      $#jread($Omega$, $pi_l$, $#vrl($ell$, $v$, $tau_l$)$)
        quad #jread($Omega$, $pi_b$, $#vrb($ell$, $tau_b$)$)
        quad #kw("disjoint") (pi_l, pi_b)$,
      $#jwrite($Omega$, $pi_l$, $#vml($ell$, $tau_l$)$, $Omega_1$)
        quad #jwrite($Omega_1$, $pi_b$, $#vmb($ell$, $v$)$, $Omega'$)$,
      $#jvreorg($Omega$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Reorg-ReservedBorrow-Cyclic],
      $#jread($Omega$, $pi_l$, $#vrl($ell$, $v_c$, $tau_l$)$)
        quad #jreadty($v_c$, $Pi_b$, $#vrb($ell$, $tau_b$)$)$,
      $#jwritety($v_c$, $Pi_b$, $#vcrb($ell$, $tau_b$)$, $v'_c$)$,
      $#jwrite($Omega$, $pi_l$,
        $#vcrl($ell$, $tau_l$, $v'_c$)$, $Omega'$)$,
      $#jvreorg($Omega$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Reorg-CyclicReservedBorrow-BreakCycle],
      $#jread($Omega$, $pi_l$, $#vcrl($ell$, $tau_l$, $v_c$)$)
        quad #jread($Omega$, $pi_b$, $#vcrb($ell$, $tau_b$)$)
        quad #kw("disjoint") (pi_l, pi_b)$,
      $#jwrite($Omega$, $pi_l$, $#vml($ell$, $tau_l$)$, $Omega_1$)
        quad #jwrite($Omega_1$, $pi_b$, $#vmb($ell$, $v_c$)$, $Omega'$)$,
      $#jvreorg($Omega$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Reorg-CyclicReservedBorrow-End],
      $#jread($Omega$, $pi_l$, $#vcrl($ell$, $tau_l$, $v_c$)$)$,
      $#jreadty($v_c$, $Pi_b$, $#vcrb($ell$, $tau_b$)$)$,
      $#jwritety($v_c$, $Pi_b$,
        $#vbot($#layout($#vcrb($ell$, $tau_b$)$)$)$, $v'_c$)$,
      $#jwrite($Omega$, $pi_l$, $v'_c$, $Omega'$)$,
      $#jvreorg($Omega$, $Omega'$)$,
    ) $),
  ),
  caption: [LLBC reorganization rules],
)

`Reorg-SharedLoan` has no condition on the absence of corresponding shared borrows:
these shared borrows simply become unusable.

= Statement evaluation

$
  r ::= #runit | #rreturn | #rbreak($m$) | #rcontinue($m$) \
  o ::= #ooutoffuel | #oabort | #vstate($r$, $Omega$)
$

Conversion of #llbca outcomes forgets the lifetime context:
#figure(
  grid(
    columns: 2,
    column-gutter: 1em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ToLLBC-Outcome-Abort],
      $$,
      $#toLLBC($#oabort$, $#oabort$)$,
    ) $,
    $ #nrule(
      name: [ToLLBC-Outcome-OutOfFuel],
      $$,
      $#toLLBC($#ooutoffuel$, $#ooutoffuel$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ToLLBC-Outcome-State],
      $#toLLBC($Omega_r$, $Omega_l$)$,
      $#toLLBC($#ostate($r$, $Gamma$, $Omega_r$)$, $#vstate($r$, $Omega_l$)$)$,
    ) $),
  ),
  caption: [Conversion from #llbca outcomes to LLBC],
)

As evaluations can diverge, we parameterize the statement and block evaluation
judgements with a fuel $n$, that must decrease whenever entering a loop
or a function call.

We move overwritten values to an anonymous binding.
We allow reorganizing the context just before evaluating a match (we need this
to mimick the view refinement of #llbca, which may eliminate some loans).

$
  #oisunit($o$) := exists Omega, thin o = #vstate($#runit$, $Omega$)
$

#figure(
  grid(
    columns: 2,
    column-gutter: 1em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Eval-Abort],
      $$,
      $#jvstmt($Omega$, $n$, $#eabort$, $#oabort$)$,
    ) $,
    $ #nrule(
      name: [Eval-Nop],
      $$,
      $#jvstmt($Omega$, $n$, $#enop$, $#vstate($#runit$, $Omega$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Return],
      $$,
      $#jvstmt($Omega$, $n$, $#ereturn$, $#vstate($#rreturn$, $Omega$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Break],
      $$,
      $#jvstmt($Omega$, $n$, $#ebreak($m$)$, $#vstate($#rbreak($m$)$, $Omega$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Continue],
      $$,
      $#jvstmt($Omega$, $n$, $#econtinue($m$)$,
        $#vstate($#rcontinue($m$)$, $Omega$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Assign],
      $#jveval($Omega$, $r v$, $v_"rv"$, $Omega_1$)
        quad #jplace($Omega_1$, $p$, $#kmut$, $v_"dest"$, $pi$)$,
      $#poverwritable($(\_ |-> v_"rv", Omega_1)$, $v_"dest"$)
        quad cal(D) tack.r #layout($v_"rv"$) ~ #layout($v_"dest"$)$,
      $#jwrite($Omega_1$, $pi$, $v_"rv"$, $Omega_2$)
        quad Omega' = #epushanon($Omega_2$, $v_"dest"$)$,
      $#jvstmt($Omega$, $n$, $#eassign($p$, $r v$)$,
        $#vstate($#runit$, $Omega'$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Assign-Abort],
      $#jvevalabort($Omega$, $r v$)$,
      $#jvstmt($Omega$, $n$, $#eassign($p$, $r v$)$, $#oabort$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Free],
      $#jplace($Omega$, $p$, $#kmut$, $#vbox($id_"box"$, $v$)$, $pi$)
        quad #poverwritable($Omega$, $v$)$,
      $#jcompat($cal(D)$, $#tbox($(#layout($v$))$)$, $tau_"bot"$)$,
      $#jwrite($Omega$, $pi$, $#vbot($tau_"bot"$)$, $Omega_1$)
        quad Omega' = #epushanon($Omega_1$, $v$)$,
      $#jvstmt($Omega$, $n$, $#efree($p$)$, $#vstate($#runit$, $Omega'$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Switch-Branch],
      $#jplace($Omega$, $p$, $#kimmut$, $v_(l i t_i)$, $pi$)
        quad #jvblock($Omega$, $n$, $b_i$, $o$)$,
      $#jvstmt($Omega$, $n$,
        $#eswitch($p$, $| #ov($l i t_i arrow.r b_i$)$,
          $(| \_ arrow.r b_"other")^?$)$, $o$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Switch-Fallback],
      $#jplace($Omega$, $p$, $#kimmut$, $v_(l i t)$, $pi$)
        quad forall i, thin l i t != l i t_i$,
      $#jvblock($Omega$, $n$, $b_"other"$, $o$)$,
      $#jvstmt($Omega$, $n$,
        $#eswitch($p$, $| #ov($l i t_i arrow.r b_i$)$,
          $| \_ arrow.r b_"other"$)$, $o$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Match],
      $#jvreorg($Omega$, $Omega_1$)$,
      $#jplace($Omega_1$, $p$, $#kimmut$,
        $#vadt($Tau$, $c$, $#ov($tau$)$, $#ov($v$)$)$, $pi$)
        quad n_l = c$,
      $#jvblock($Omega_1$, $n$, $b_l$, $o$)$,
      $#jvstmt($Omega$, $n$,
        $#ematch($p$, $| #ov($#dcons($Tau$, $n_l$) arrow.r b_l$)$)$, $o$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Block-Empty],
      $#jvreorg($Omega$, $Omega'$)$,
      $#jvblock($Omega$, $n$, $#bnil$, $#vstate($#runit$, $Omega'$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Block-Seq-Continue],
      $#jvreorg($Omega$, $Omega_1$)$,
      $#jvstmt($Omega_1$, $n$, $s$, $#vstate($#runit$, $Omega_2$)$)
        quad #jvblock($Omega_2$, $n$, $b$, $o$)$,
      $#jvblock($Omega$, $n$, $#bcons($s$, $b$)$, $o$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Block-Seq-Exit],
      $#jvreorg($Omega$, $Omega_1$)$,
      $#jvstmt($Omega_1$, $n$, $s$, $o$) quad not #oisunit($o$)$,
      $#jvblock($Omega$, $n$, $#bcons($s$, $b$)$, $o$)$,
    ) $),
  ),
  caption: [LLBC statement and block evaluation rules],
)

== Loop evaluation

We define a lifting operation to propagate the outcome of evaluating
a loop body (it is partial on purpose):

$
  #olift($#oabort$) &:= #oabort \
  #olift($#ooutoffuel$) &:= #ooutoffuel \
  #olift($#vstate($#rreturn$, $Omega$)$)
    &:= #vstate($#rreturn$, $Omega$) \
  #olift($#vstate($#rbreak($0$)$, $Omega$)$)
    &:= #vstate($#runit$, $Omega$) \
  #olift($#vstate($#rbreak($(m + 1)$)$, $Omega$)$)
    &:= #vstate($#rbreak($m$)$, $Omega$) \
  #olift($#vstate($#rcontinue($(m + 1)$)$, $Omega$)$)
    &:= #vstate($#rcontinue($m$)$, $Omega$)
$

#figure(
  grid(
    columns: 1,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Eval-Loop-OutOfFuel],
      $$,
      $#jvstmt($Omega$, $0$, $#eloop($b$)$, $#ooutoffuel$)$,
    ) $,
    $ #nrule(
      name: [Eval-Loop-Continue],
      $#jvblock($Omega$, $n$, $b$, $#vstate($#rcontinue($0$)$, $Omega'$)$)
        quad #jvstmt($Omega'$, $n$, $#eloop($b$)$, $o$)$,
      $#jvstmt($Omega$, $n + 1$, $#eloop($b$)$, $o$)$,
    ) $,
    $ #nrule(
      name: [Eval-Loop-Exit],
      $#jvblock($Omega$, $n$, $b$, $o$) quad #olift($o$) = o'$,
      $#jvstmt($Omega$, $n + 1$, $#eloop($b$)$, $o'$)$,
    ) $,
  ),
  caption: [LLBC loop evaluation rules],
)

== Function calls

For a function declaration $f_d$, $sigma$ replaces its lifetime and type
parameters with the supplied arguments. It acts on the body but
also the layout annotations (this is important for type variables).
The call frame is initialized in reverse declaration order, as in BC:

$
  #denvcall($f_d$, $sigma$, $#ov($v$)$) :=
    & #ov($x_#kw("local") |-> #vbot($#tsubst($sigma$, $tau_#kw("local")$)$)$), \
    & #ov($x_#kw("arg") |-> v$), \
    & #xout |-> #vbot($#tsubst($sigma$, $#dfield($f_d$, "output")$)$) \
  #epopframe($[]$) &:= [] \
  #epopframe($(#eframe :: Omega)$) &:= Omega \
  #epopframe($((b |-> v) :: Omega)$)
    &:= (\_ |-> v) :: #epopframe($Omega$)
$

#figure(
  grid(
    columns: 1,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Call-Init],
      $#dlookup($cal(D)$, $f$) = f_d$,
      $#ov($alpha_i$).#kw("length") = #dfield($f_d$, "lifetimes").#kw("length")
        quad #ov($tau_j$).#kw("length") = #dfield($f_d$, "typeVars").#kw("length")$,
      $#jvops($Omega$, $(#ov($o p$))$, $(#ov($v$))$, $Omega_m$)
        quad #jvsub($#loansOf($Omega_m$)$, $(#ov($v$))$, $(#ov($v'_k$))$)$,
      $#ov($v'_k$).#kw("length") = #dfield($f_d$, "inputs").#kw("length")$,
      $sigma = {#dat($f_d$, "lifetimes", $i$) |-> alpha_i,
        #dat($f_d$, "typeVars", $j$) |-> tau_j}$,
      $forall k. quad cal(D) tack.r #layout($v'_k$) ~
        #tsubst($sigma$, $(#dat($f_d$, "inputs", $k$)).#kw("type")$)$,
      $Omega_e = #denvcall($f_d$, $sigma$, $#ov($v'_k$)$), #eframe, Omega_m
        quad b = #tsubst($sigma$, $#dfield($f_d$, "body")$)$,
      $#jcallinit($Omega$, $f$, $#ov($alpha_i$)$, $#ov($tau_j$)$, $#ov($o p$)$, $b$, $Omega_e$)$,
    ) $,
  ),
  caption: [LLBC function call initialization],
)

Before moving the result out of #xout and popping the callee frame,
Eval-Call-Body-Return checks that every value bound in the current frame
(including #xout) is overwritable (@sec-llbc-overwritable): it has no outer
loans that are still borrowed.

#figure(
  grid(
    columns: 1,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Eval-Call-OutOfFuel],
      $$,
      $#jvstmt($Omega$, $0$,
        $#ecall($p$, $f$, $#ov($alpha$)$, $#ov($tau$)$, $#ov($o p$)$)$,
        $#ooutoffuel$)$,
    ) $,
    $ #nrule(
      name: [Eval-Call-Body-Return],
      $#jcallinit($Omega$, $f$, $#ov($alpha$)$, $#ov($tau$)$, $#ov($o p$)$, $b$, $Omega_e$)$,
      $#jvblock($Omega_e$, $n$, $b$, $#vstate($#rreturn$, $Omega_1$)$)$,
      $forall (#ebinding($b'$, $v$)) in #ebindings($#ecurframe($Omega_1$)$),
        thin #poverwritable($Omega_1$, $v$)$,
      $#jveval($Omega_1$, $#emove($#xout$)$, $v_"out"$, $Omega_2$)$,
      $Omega_3 = #epopframe($Omega_2$)
        quad #jplace($Omega_3$, $p$, $#kmut$, $v_"dest"$, $pi$)$,
      $#poverwritable($(\_ |-> v_"out", Omega_3)$, $v_"dest"$)
        quad cal(D) tack.r #layout($v_"out"$) ~ #layout($v_"dest"$)$,
      $#jwrite($Omega_3$, $pi$, $v_"out"$, $Omega_4$)
        quad Omega' = #epushanon($Omega_4$, $v_"dest"$)$,
      $#jvstmt($Omega$, $n + 1$,
        $#ecall($p$, $f$, $#ov($alpha$)$, $#ov($tau$)$, $#ov($o p$)$)$,
        $#vstate($#runit$, $Omega'$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Call-Body-Stop],
      $#jcallinit($Omega$, $f$, $#ov($alpha$)$, $#ov($tau$)$, $#ov($o p$)$, $b$, $Omega_e$)$,
      $#jvblock($Omega_e$, $n$, $b$, $o$)
        quad o in {#oabort, #ooutoffuel}$,
      $#jvstmt($Omega$, $n + 1$,
        $#ecall($p$, $f$, $#ov($alpha$)$, $#ov($tau$)$, $#ov($o p$)$)$, $o$)$,
    ) $,
  ),
  caption: [LLBC call evaluation rules],
)

Calling a function pointer first evaluates the operand giving the function pointer,
then proceeds like a regular call, using erased lifetime arguments. As in
#llbca, we allow reorganizations just before and just after the call (they
simulate the reorganizations of the #llbca rules, which are used to introduce,
then end, the lifetimes needed to instantiate the function).

#figure(
  grid(
    columns: 1,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Eval-CallPtr-OutOfFuel],
      $$,
      $#jvstmt($Omega$, $0$, $#ecallptr($p$, $o p_f$, $#ov($alpha$)$, $#ov($o p$)$)$, $#ooutoffuel$)$,
    ) $,
    $ #nrule(
      name: [Eval-CallPtr-Body-Return],
      $#jvreorg($Omega$, $Omega'_0$)
        quad #jveval($Omega'_0$, $o p_f$, $#vfnptr($f$, $#ov($tau$)$)$, $Omega_0$)
        quad #dlookup($cal(D)$, $f$) = f_d$,
      $#jcallinit($Omega_0$, $f$, $#erased-args($f_d$)$, $#ov($tau$)$, $#ov($o p$)$, $b$, $Omega_e$)$,
      $#jvblock($Omega_e$, $n$, $b$, $#vstate($#rreturn$, $Omega_1$)$)$,
      $forall (#ebinding($b'$, $v$)) in #ebindings($#ecurframe($Omega_1$)$),
        thin #poverwritable($Omega_1$, $v$)$,
      $#jveval($Omega_1$, $#emove($#xout$)$, $v_"out"$, $Omega_2$)$,
      $Omega_3 = #epopframe($Omega_2$)
        quad #jplace($Omega_3$, $p$, $#kmut$, $v_"dest"$, $pi$)$,
      $#poverwritable($(\_ |-> v_"out", Omega_3)$, $v_"dest"$)
        quad cal(D) tack.r #layout($v_"out"$) ~ #layout($v_"dest"$)$,
      $#jwrite($Omega_3$, $pi$, $v_"out"$, $Omega_4$)
        quad Omega_5 = #epushanon($Omega_4$, $v_"dest"$)
        quad #jvreorg($Omega_5$, $Omega'$)$,
      $#jvstmt($Omega$, $n + 1$, $#ecallptr($p$, $o p_f$, $#ov($alpha$)$, $#ov($o p$)$)$,
        $#vstate($#runit$, $Omega'$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-CallPtr-Body-Stop],
      $#jvreorg($Omega$, $Omega'_0$)
        quad #jveval($Omega'_0$, $o p_f$, $#vfnptr($f$, $#ov($tau$)$)$, $Omega_0$)
        quad #dlookup($cal(D)$, $f$) = f_d$,
      $#jcallinit($Omega_0$, $f$, $#erased-args($f_d$)$, $#ov($tau$)$, $#ov($o p$)$, $b$, $Omega_e$)$,
      $#jvblock($Omega_e$, $n$, $b$, $o$)
        quad o in {#oabort, #ooutoffuel}$,
      $#jvstmt($Omega$, $n + 1$, $#ecallptr($p$, $o p_f$, $#ov($alpha$)$, $#ov($o p$)$)$, $o$)$,
    ) $,
  ),
  caption: [LLBC function pointer call evaluation rules],
)
