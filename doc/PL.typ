#set figure(gap: 1em)
#show figure: set block(breakable: true)
#set page(numbering: "1")
#set heading(numbering: "1.1.1")
#show link: set text(fill: blue)
#show heading.where(level: 1): set text(size: 18pt)
#show heading.where(level: 2): set text(size: 14pt)
#show heading.where(level: 3): set text(size: 12pt)

#align(center, text(size: 24pt, weight: "bold")[The Pointer Language])

#import "helpers.typ": *

#let pvptr(p, t) = $#kw("ptr") thin #p thin #t$
#let pvadt(t, n, ts, vs) = $#dcons(t, n) chevron.l #ts chevron.r \(#vs\)$
#let layout(v) = llbcLayout($cal(D)$, v)
#let compat(t, u) = jcompat($cal(D)$, t, u)
#let pointerof(t, u) = $#kw("is_pointer_of")_cal(D) (#t, #u)$
#let erased-args(t) = $(#ov($#lerased$))_(#dfield(t, "lifetimes").#kw("length"))$
#let heap(s) = $#s.#kw("heap")$
#let env(s) = $#s.#kw("env")$
#let setheap(s, h) = $\(#h, #env(s)\)$
#let dom(h) = $#kw("dom") \(#h\)$
#let sread(s, p, v) = $tack.r #s [#p] = #v$
#let swrite(s, p, v, s2) = $cal(D) tack.r #s [#p] <- #v => #s2$
#let vread(v, ps, w) = $tack.r #v [#ps] = #w$
#let vwrite(v, ps, w, v2) = $cal(D) tack.r #v [#ps] <- #w => #v2$
#let place(s, p, v, pi) = $cal(D), #s tack.r #p => #v, #pi$
#let placeval(s, pi, v, ps, w, pi2) = $
  cal(D), #s tack.r #pi, #v [#ps] => #w, #pi2$
#let evalop(s, e, v) = $cal(D), #s tack.r #e arrow.b.double #v$
#let eval(s, e, v, s2) = $cal(D), #s tack.r #e arrow.b.double #v, #s2$
#let evalabort(s, e) = $cal(D), #s tack.r #e arrow.b.double #oabort$
#let stmt(s, n, term, out) = $cal(D), #s tack.r_#n #term arrow.b.double #out$
#let allocframe(s, bs, s2) = $
  #kw("alloc_frame") \(#s, #bs\) = #s2$
#let callinit(s, f, ls, ts, ops, s2, b) = $
  #kw("init_call") cal(D) thin #s thin #f thin #ls thin #ts thin #ops = #s2, #b$
#let pop(s, s2) = $#kw("pop_frame") \(#s\) = #s2$
#let proginit(f, v, s2, b) = plProgramInit($cal(D)$, f, v, s2, b)
#let progeval(n, f, v, out) = plEvalProgram($cal(D)$, n, f, v, out)
#let rules2(columns: (1fr, 1fr), ..rs) = {
  grid(columns: columns, column-gutter: 1em, row-gutter: 1.2em, ..rs)
}

= Values and states

PL operates on the same AST and declaration context $cal(D)$ as BC, but defines a
different semantics that models borrows as pointers and ignores lifetimes.
We reuse BC types for layout information - we directly reuse the BC types as they
are used for type declarations, function signatures, and type annotations (in
function calls for instance).
As we do not model type sizes (in bytes), we track
the type of values when evaluating place projections; in particular, we require
dereferenced values to have the layout expected by the pointer (see `PlaceProj-Deref`).
This is important
because otherwise the field projections (i.e., the offsets) might dynamically depend
on runtime values: we have to make sure these projections operate over statically
known types, so that we should in principle be able to compile them down to fixed
byte offsets after the program is monomorphized.
Moreover, not modelling type sizes implies that we do not reason about the fact that ADT
values must have a statically known size: this has to be enforced separately.

*Values, environments, and states:*
$
  v ::=& &"          "& "value" \
    & #kw("true") | #kw("false") | n : tau_"int" && "literal values" \
    & (#ov($v$)) && "tuple" \
    & #pvadt($Tau$, $n$, $#ov($tau$)$, $#ov($v$)$) && "ADT value" \
    & #vbot($tau$) && "bottom (with layout)" \
    & #pvptr($pi$, $tau$) && "pointer (with layout)" \
    & #vfnptr($f$, $#ov($tau$)$) && "function pointer (with its type arguments)" \
  id_"block" &&& "block identifier" \
  #kw("block") ::=& v | #kw("freed") && "valid or freed block" \
  H ::=& {#ov($id_"block" |-> #kw("block")$)} && "heap (finite partial map)" \
  e ::=& x |-> id_"block" | #eframe && "environment element" \
  Omega ::=& [] | e :: Omega && "environment" \
  S ::=& (H, Omega) && "state"
$

PL uses a structured memory model: a block (or allocation) id either maps
to a value or is marked as `freed` so as not to reuse its id,
while stack variables map to block ids.

*State projections:*
$
  #heap($(H, Omega)$) &:= H \
  #env($(H, Omega)$) &:= Omega
$

We use the standard notations $H[id_"block"]$ and
$H[id_"block" := #kw("block")]$ for lookups and updates, respectively.

*Paths:*
$
  Pi ::=& #pempty | .i :: Pi &"          "& "field projection sequence" \
  pi ::=& (id_"block", Pi) && "physical path"
$
$
  (id_"block", Pi) pconcat Q := (id_"block", Pi pconcat Q).
$

Paths are simply sequences of projections starting at a block id.

== Layout

We define a function that computes the layout (a BC type) of a PL value.
Note that the layout stored in a pointer is not the layout of the pointee but the layout
of the full pointer: we do this because a pointer may represent a shared/mutable/reserved
borrow or a box, and the compatibility relation over BC types distinguishes these cases.

$
  #layout($v_"lit"$) &:= tau_"lit" \
  #layout($(#ov($v$))$) &:= (#ov($#layout($v$)$)) \
  #layout($#pvadt($Tau$, $n$, $#ov($tau$)$, $#ov($v$)$)$)
    &:= #tadt($Tau$, $#erased-args($T_d$)$, $#ov($tau$)$)
      quad ("where" #dlookup($cal(D)$, $Tau$) = T_d) \
  #layout($#vbot($tau$)$) &:= tau \
  #layout($#pvptr($pi$, $tau$)$) &:= tau \
  #layout($#vfnptr($f$, $#ov($tau$)$)$)
    &:= #tfnsig($cal(D)$, $f$, $#erased-args($f_d$)$, $#erased-args($f_d$)$, $#ov($tau$)$)
      quad ("where" #dlookup($cal(D)$, $f$) = f_d)
$

We overload compatibility to relate a PL value to a BC type:
$
  #compat($v$, $tau$) :=
    exists tau'. thin #layout($v$) = tau' and #compat($tau'$, $tau$).
$

== Variable lookup

Variable lookups stop at the first frame (they are not defined for #eframe):
$
  #kw("lookup") ((x |-> id_"block") :: Omega, x) &:= id_"block" \
  #kw("lookup") ((y |-> id_"block") :: Omega, x)
    &:= #kw("lookup") (Omega, x) quad (x != y)
$

= Path access

#figure(
  rules2(
    $ #nrule(name: [Read-Base],
      $H [id_"block"] = v$,
      $#vread($v$, $Pi$, $w$)$,
      $#sread($H$, $(id_"block", Pi)$, $w$)$) $,
    $ #nrule(name: [Read-Empty],
      $$,
      $#vread($v$, $#pempty$, $v$)$) $,
    $ #nrule(name: [Read-FieldTuple],
      $i < #ov($v_i$).#kw("length")$,
      $#vread($v_i$, $Pi$, $w$)$,
      $#vread($(#ov($v_i$))$, $.i :: Pi$, $w$)$) $,
    $ #nrule(name: [Read-FieldAdt],
      $i < #ov($v_i$).#kw("length")$,
      $#vread($v_i$, $Pi$, $w$)$,
      $#vread($(#pvadt($Tau$, $n$, $#ov($tau$)$, $#ov($v_i$)$))$, $.i :: Pi$, $w$)$) $,
  ),
  caption: [Path reads rules],
)

#figure(
  grid(columns: 2, row-gutter: 1.2em,
    $ #nrule(name: [Write-Base],
      $H [id_"block"] = v$,
      $#vwrite($v$, $Pi$, $w$, $v'$)$,
      $#swrite($H$, $(id_"block", Pi)$, $w$, $H [id_"block" := v']$)$) $,
    $ #nrule(name: [Write-Empty],
      $#vwrite($v$, $#pempty$, $w$, $w$)$) $,
    $ #nrule(name: [Write-FieldTuple],
      $i < #ov($v_i$).#kw("length")$,
      $#vwrite($v_i$, $Pi$, $w$, $v'_i$)$,
      $#vwrite($(#ov($v_i$))$, $.i :: Pi$, $w$, $(#ov($v_i$) [i := v'_i])$)$) $,
    $ #nrule(name: [Write-FieldAdt],
      $i < #ov($v_i$).#kw("length")$,
      $#vwrite($v_i$, $Pi$, $w$, $v'_i$)$,
      $#vwrite($(#pvadt($Tau$, $n$, $#ov($tau$)$, $#ov($v_i$)$))$, $.i :: Pi$, $w$,
        $#pvadt($Tau$, $n$, $#ov($tau$)$, $#ov($v_i$) [i := v'_i]$)$)$) $,
  ),
  caption: [Path writes rules],
)

We overload reads and writes on states by delegating to their heaps:
$
  #sread($S$, $pi$, $v$) &:= #sread($#heap($S$)$, $pi$, $v$) \
  #swrite($S$, $pi$, $v$, $S'$)
    &:= #swrite($#heap($S$)$, $pi$, $v$, $#heap($S'$)$)
      and #env($S'$) = #env($S$).
$

= Place evaluation

#figure(
  grid(columns: 2, row-gutter: 1.2em,
    grid.cell(colspan: 2,
    $ #nrule(name: [Place-Base],
      $#kw("lookup") (#env($S$), x) = id_"block"$,
      $#sread($S$, $(id_"block", #pempty)$, $v$)$,
      $#placeval($S$, $(id_"block", #pempty)$, $v$, $P$, $w$, $pi$)$,
      $#place($S$, $(x, P)$, $w$, $pi$)$) $),
    $ #nrule(name: [PlaceProj-Base],
      $$,
      $#placeval($S$, $pi$, $v$, $#pempty$, $v$, $pi$)$) $,
    $ #nrule(name: [PlaceProj-Deref],
      $#sread($S$, $pi_b$, $v$)$,
      $#pointerof($tau$, $tau'$)$,
      $#compat($v$, $tau'$)$,
      $#placeval($S$, $pi_b$, $v$, $P$, $w$, $pi'$)$,
      $#placeval($S$, $pi$, $(#pvptr($pi_b$, $tau$))$, $* :: P$, $w$, $pi'$)$) $,
    grid.cell(colspan: 2,
    $ #nrule(name: [PlaceProj-Field-Tuple],
      $i < #ov($v_i$).#kw("length")$,
      $#placeval($S$, $pi pconcat [.i]$, $v_i$, $P$, $w$, $pi'$)$,
      $#placeval($S$, $pi$, $(#ov($v_i$))$, $.i :: P$, $w$, $pi'$)$) $),
    grid.cell(colspan: 2,
    $ #nrule(name: [PlaceProj-Field-Adt],
      $i < #ov($v_i$).#kw("length")$,
      $#placeval($S$, $pi pconcat [.i]$, $v_i$, $P$, $w$, $pi'$)$,
      $#placeval($S$, $pi$, $(#pvadt($Tau$, $n$, $#ov($tau$)$, $#ov($v_i$)$))$,
        $.i :: P$, $w$, $pi'$)$) $),
  ),
  caption: [Place evaluation rules],
)

Rule `PlaceProj-Deref` uses the predicate $#pointerof($tau_"ptr"$, $tau$)$,
that states that $tau_"ptr"$ is a pointer to a pointee of type $tau$.
We need this to make sure the dereferenced value has the expected layout.
$
  #pointerof($tau_"ptr"$, $tau$) &:=
    (exists alpha^?, tau_p. thin
      #compat($tau_"ptr"$, $#tmutb($alpha^?$, $tau_p$, $tau$)$)) \
  &quad or (exists alpha^?. thin
    #compat($tau_"ptr"$, $#tshrb($alpha^?$, $tau$)$)) \
  &quad or (exists alpha^?, beta^?, tau_f. thin
    #compat($tau_"ptr"$, $#tresb($alpha^?$, $tau$, $beta^?$, $tau_f$)$)) \
  &quad or #compat($tau_"ptr"$, $#tbox($tau$)$).
$

= Operand and rvalue evaluation

Evaluating an operand does not update the state.
Both `move` and `copy` perform the equivalent of a `memcpy`: they unconditionally
duplicate the value as is, even if the value contains $bot$.

#figure(
  grid(columns: 2, row-gutter: 1.2em,
    $ #nrule(name: [Op-Literal],
      $$,
      $#evalop($S$, $v_(l i t)$, $v_(l i t)$)$) $,
    $ #nrule(name: [Op-Move],
      $#place($S$, $p$, $v$, $pi$)$,
      $#evalop($S$, $#emove($p$)$, $v$)$) $,
    $ #nrule(name: [Op-Copy],
      $#place($S$, $p$, $v$, $pi$)$,
      $#evalop($S$, $#ecopy($p$)$, $v$)$) $,
    $ #nrule(name: [Op-Tuple],
      $m = #ov($o p_i$).#kw("length") = #ov($v_i$).#kw("length")$,
      $forall i < m. thin #evalop($S$, $o p_i$, $v_i$)$,
      $#evalop($S$, $(#ov($o p_i$))$, $(#ov($v_i$))$)$) $,
    grid.cell(colspan: 2,
    $ #nrule(name: [Op-Cons],
      $#dlookup($cal(D)$, $Tau$) = T_d
        quad n < #dfield($T_d$, "constructors").#kw("length")$,
      $#ov($alpha_i$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length")
        quad #ov($tau_j$).#kw("length") = #dfield($T_d$, "typeVars").#kw("length")$,
      $m = #ov($o p_k$).#kw("length") = #ov($v_k$).#kw("length")
        quad #ov($v_k$).#kw("length") = #dcons($T_d$, $n$).#kw("fields").#kw("length")$,
      $forall k < m. thin #evalop($S$, $o p_k$, $v_k$)$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha_i,
        #dat($T_d$, "typeVars", $j$) |-> tau_j}$,
      $forall k < m. thin #compat($#layout($v_k$)$,
        $#tsubst($sigma$, dconsfield($T_d$, $n$, $k$))$)$,
      $#evalop($S$, $#ocons($Tau$, $n$, $#ov($alpha_i$)$, $#ov($tau_j$)$, $#ov($o p_k$)$)$,
        $#pvadt($Tau$, $n$, $#ov($tau_j$)$, $#ov($v_k$)$)$)$) $),
  ),
  caption: [Operand evaluation rules],
)

Rvalues are allowed to abort (binops like division are rvalues).
They may allocate blocks, so their judgement updates the state.

#figure(
  grid(columns: 2, row-gutter: 1.2em,
    $ #nrule(name: [Rv-Operand],
      $#evalop($S$, $o p$, $v$)$,
      $#eval($S$, $o p$, $v$, $S$)$) $,
    $ #nrule(name: [Rv-MutableBorrow],
      $#place($S$, $p$, $v$, $pi$)$,
      $tau = #tmutb($#lerased$, $#layout($v$)$, $#layout($v$)$)$,
      $#eval($S$, $#embrw($p$)$, $#pvptr($pi$, $tau$)$, $S$)$) $,
    $ #nrule(name: [Rv-SharedBorrow],
      $#place($S$, $p$, $v$, $pi$)$,
      $tau = #tshrb($#lerased$, $#layout($v$)$)$,
      $#eval($S$, $#ebrw($p$)$, $#pvptr($pi$, $tau$)$, $S$)$) $,
    $ #nrule(name: [Rv-ReservedBorrow],
      $#place($S$, $p$, $v$, $pi$)$,
      $tau = #tmutb($#lerased$, $#layout($v$)$, $#layout($v$)$)$,
      $#eval($S$, $#tpbrw($p$)$, $#pvptr($pi$, $tau$)$, $S$)$) $,
    $ #nrule(name: [Rv-FnPtr],
      $#dlookup($cal(D)$, $f$) = f_d$,
      $#ov($kappa$).#kw("length") = #dfield($f_d$, "lifetimes").#kw("length")$,
      $#ov($tau$).#kw("length") = #dfield($f_d$, "typeVars").#kw("length")$,
      $#eval($S$, $#efnptr($f$, $n$, $#ov($kappa$)$, $#ov($tau$)$)$, $#vfnptr($f$, $#ov($tau$)$)$, $S$)$) $,
    $ #nrule(name: [Rv-New],
      $#evalop($S$, $o p$, $v$)
        quad id_"block" in.not #dom($#heap($S$)$)$,
      $pi = (id_"block", #pempty)$,
      $tau = #tbox($#layout($v$)$)$,
      $S' = #setheap($S$, $#heap($S$) [id_"block" := v]$)$,
      $#eval($S$, $#enew($o p$)$, $#pvptr($pi$, $tau$)$, $S'$)$) $,
    $ #nrule(name: [Rv-BoolNot],
      $#evalop($S$, $o p$, $b : #tbool$)$,
      $#eval($S$, $!o p$, $#vboolneg($b : #tbool$)$, $S$)$) $,
    $ #nrule(name: [Rv-BinOp-Arith],
      $#evalop($S$, $o p_0$, $n : tau_"int"$)
        quad #evalop($S$, $o p_1$, $m : tau_"int"$)$,
      $not #varithabort($dot.o_"arith"$, $n : tau_"int"$, $m : tau_"int"$)$,
      $#eval($S$, $o p_0 dot.o_"arith" o p_1$,
        $#varith($dot.o_"arith"$, $n : tau_"int"$, $m : tau_"int"$)$, $S$)$) $,
    $ #nrule(name: [Rv-BinOp-Abort],
      $#evalop($S$, $o p_0$, $n : tau_"int"$)
        quad #evalop($S$, $o p_1$, $m : tau_"int"$)$,
      $#varithabort($dot.o_"arith"$, $n : tau_"int"$, $m : tau_"int"$)$,
      $#evalabort($S$, $o p_0 dot.o_"arith" o p_1$)$) $,
    $ #nrule(name: [Rv-BinOp-Cmp],
      $#evalop($S$, $o p_0$, $n : tau_"int"$)
        quad #evalop($S$, $o p_1$, $m : tau_"int"$)$,
      $#eval($S$, $o p_0 dot.o_"cmp" o p_1$,
        $#vcmp($dot.o_"cmp"$, $n : tau_"int"$, $m : tau_"int"$)$, $S$)$) $,
    $ #nrule(name: [Rv-BinOp-BoolCmp],
      $#evalop($S$, $o p_0$, $b : #tbool$)
        quad #evalop($S$, $o p_1$, $b' : #tbool$)$,
      $#eval($S$, $o p_0 dot.o_"cmp" o p_1$,
        $#vcmp($dot.o_"cmp"$, $b : #tbool$, $b' : #tbool$)$, $S$)$) $,
  ),
  caption: [Rvalue evaluation rules],
)

The operations #raw("arith") and #raw("cmp") are defined the obvious way: addition,
subtraction and multiplication wrap (modulo $2^(#pwidth($tau_"int"$))$), division truncates
toward zero, the remainder has the sign of the dividend, comparisons read signed integers in
two's complement, and $#kw("false") < #kw("true")$. Division and remainder abort when the
divisor is 0, or when a signed division overflows ($-2^(#pwidth($tau_"int"$) - 1) slash -1$):
$
  & #varithabort($dot.o_"arith"$, $n : tau_"int"$, $m : tau_"int"$) := \
  & quad dot.o_"arith" in {#bdiv, #brem} and
      (m = 0 or (#psigned($tau_"int"$) and n = 2^(#pwidth($tau_"int"$) - 1)
        and m = 2^(#pwidth($tau_"int"$)) - 1))
$
where the bit vectors $n$, $m$ are read as natural numbers.

= Statements and blocks

*Outcomes:*
$
  o ::=& &"          "& "evaluation outcome" \
    & #ooutoffuel && "exhausted fuel" \
    & #oabort && "aborted execution" \
    & (r, S) && "result and new state"
$
$
  #oisunit($o$) := exists S. thin o = (#runit, S).
$

As executions can diverge we keep track of a fuel parameter that decreases
whenever we evaluate a loop iteration or enter a function call; we abort whenever
the fuel is exhausted.

#figure(
  grid(columns: 2, row-gutter: 1.2em,
    $ #nrule(name: [Eval-Abort],
      $$,
      $#stmt($S$, $n$, $#eabort$, $#oabort$)$) $,
    $ #nrule(name: [Eval-Return],
      $$,
      $#stmt($S$, $n$, $#ereturn$, $(#rreturn, S)$)$) $,
    $ #nrule(name: [Eval-Break],
      $$,
      $#stmt($S$, $n$, $#ebreak($m$)$, $(#rbreak($m$), S)$)$) $,
    $ #nrule(name: [Eval-Continue],
      $$,
      $#stmt($S$, $n$, $#econtinue($m$)$,
        $(#rcontinue($m$), S)$)$) $,
    $ #nrule(name: [Eval-Assign],
      $#eval($S$, $r v$, $v_"rv"$, $S_1$)$,
      $#place($S_1$, $p$, $v_"dest"$, $pi$)$,
      $#compat($#layout($v_"rv"$)$, $#layout($v_"dest"$)$)$,
      $#swrite($S_1$, $pi$, $v_"rv"$, $S_2$)$,
      $#stmt($S$, $n$, $#eassign($p$, $r v$)$, $(#runit, S_2)$)$) $,
    $ #nrule(name: [Eval-Assign-Abort],
      $#evalabort($S$, $r v$)$,
      $#stmt($S$, $n$, $#eassign($p$, $r v$)$, $#oabort$)$) $,
    $ #nrule(name: [Eval-Free],
      $#place($S$, $p$, $#pvptr($(id_"block", #pempty)$, $tau$)$, $pi$)$,
      $#heap($S$) [id_"block"] = v$,
      $forall x. thin (x |-> id_"block") in.not #env($S$)$,
      $S' = #setheap($S$, $#heap($S$) [id_"block" := #kw("freed")]$)$,
      $#stmt($S$, $n$, $#efree($p$)$,
        $(#runit, S')$)$) $,
    $ #nrule(name: [Eval-Nop],
      $$,
      $#stmt($S$, $n$, $#enop$, $(#runit, S)$)$) $,
  ),
  caption: [Statement evaluation (without switches, matches, loops, and function calls)],
)

We can only free blocks that are heap allocated (that is, that are not used
by stack variables). Whenever we free a block, we replace its value with `freed`,
meaning the block is invalid.

#figure(
  grid(columns: 2, row-gutter: 1.2em,
    $ #nrule(name: [Eval-Switch-Branch],
      $#place($S$, $p$, $v_(l i t_i)$, $pi$)$,
      $#stmt($S$, $n$, $b_i$, $o$)$,
      $#stmt($S$, $n$,
        $#eswitch($p$, $| #ov($l i t_i arrow.r b_i$)$,
          $(| \_ arrow.r b_"other")^?$)$, $o$)$) $,
    $ #nrule(name: [Eval-Switch-Fallback],
      $#place($S$, $p$, $v_(l i t)$, $pi$)$,
      $forall i. thin v_(l i t) != l i t_i$,
      $#stmt($S$, $n$, $b_"other"$, $o$)$,
      $#stmt($S$, $n$,
        $#eswitch($p$, $| #ov($l i t_i arrow.r b_i$)$,
          $| \_ arrow.r b_"other"$)$, $o$)$) $,
    $ #nrule(name: [Eval-Match],
      $#place($S$, $p$, $#pvadt($Tau$, $c$, $#ov($tau$)$, $#ov($v$)$)$, $pi$)$,
      $n_l = c$,
      $#stmt($S$, $n$, $b_l$, $o$)$,
      $#stmt($S$, $n$,
        $#ematch($p$, $| #ov($#dcons($Tau$, $n_l$) arrow.r b_l$)$)$, $o$)$) $,
    $ #nrule(name: [Eval-Block-Empty],
      $$,
      $#stmt($S$, $n$, $#bnil$, $(#runit, S)$)$) $,
    $ #nrule(name: [Eval-Block-Seq-Continue],
      $#stmt($S$, $n$, $s$, $(#runit, S_1)$)$,
      $#stmt($S_1$, $n$, $b$, $o$)$,
      $#stmt($S$, $n$, $#bcons($s$, $b$)$, $o$)$) $,
    $ #nrule(name: [Eval-Block-Seq-Exit],
      $#stmt($S$, $n$, $s$, $o$)$,
      $not #oisunit($o$)$,
      $#stmt($S$, $n$, $#bcons($s$, $b$)$, $o$)$) $,
  ),
  caption: [PL branching and block evaluation],
)

== Loops

We define an #olift function to lift outcomes outside of loops; this is
undefined on $#rcontinue($0$)$ and $()$ on purpose: for $#rcontinue($0$)$,
we should continue iterating, while we only allow exiting with an explicit
$#rbreak($0$)$.

$
  #olift($#oabort$) &:= #oabort \
  #olift($#ooutoffuel$) &:= #ooutoffuel \
  #olift($(#rreturn, S)$) &:= (#rreturn, S) \
  #olift($(#rbreak($0$), S)$) &:= (#runit, S) \
  #olift($(#rbreak($(m + 1)$), S)$) &:= (#rbreak($m$), S) \
  #olift($(#rcontinue($(m + 1)$), S)$) &:= (#rcontinue($m$), S)
$

#figure(
  grid(columns: 2, row-gutter: 1.2em,
    $ #nrule(name: [Eval-Loop-OutOfFuel],
      $$,
      $#stmt($S$, $0$, $#eloop($b$)$, $#ooutoffuel$)$) $,
    $ #nrule(name: [Eval-Loop-Exit],
      $#stmt($S$, $n$, $b$, $o$) quad #olift($o$) = o'$,
      $#stmt($S$, $n + 1$, $#eloop($b$)$, $o'$)$) $,
    grid.cell(colspan: 2,
    $ #nrule(name: [Eval-Loop-Continue],
      $#stmt($S$, $n$, $b$, $(#rcontinue($0$), S')$)$,
      $#stmt($S'$, $n$, $#eloop($b$)$, $o$)$,
      $#stmt($S$, $n + 1$, $#eloop($b$)$, $o$)$) $),
  ),
  caption: [Loop evaluation],
)

== Function calls and frame allocation

#figure(
  grid(columns: 2, row-gutter: 1.2em,
    $ #nrule(name: [AllocFrame-Empty],
      $$,
      $#allocframe($(H, Omega)$, $[]$, $(H, #eframe :: Omega)$)$) $,
    $ #nrule(name: [AllocFrame-Cons],
      $#allocframe($(H, Omega)$, $#kw("vars")$, $(H', Omega')$)$,
      $id_"block" in.not #dom($H'$)$,
      $H'' = H' [id_"block" := v]$,
      $Omega'' = (x |-> id_"block") :: Omega'$,
      $#allocframe($(H, Omega)$, $(x, v) :: #kw("vars")$,
        $(H'', Omega'')$)$) $,
    $ #nrule(name: [PopFrame-Frame],
      $$,
      $#pop($(H, #eframe :: Omega)$, $(H, Omega)$)$) $,
    $ #nrule(name: [PopFrame-Binding],
      $#pop($(H, Omega)$, $(H', Omega')$)$,
      $H'' = H' [id_"block" := #kw("freed")]$,
      $#pop($(H, (x |-> id_"block") :: Omega)$,
        $(H'', Omega')$)$) $,
  ),
  caption: [Stack allocation and deallocation],
)

#figure(
  grid(columns: 1, row-gutter: 1.2em,
    $ #nrule(name: [Call-Init],
      $#dlookup($cal(D)$, $f$) = f_d$,
      $#dfield($f_d$, "inputs") = #ov($x^k_"input" : tau^k_"input"$)$,
      $#dfield($f_d$, "locals") = #ov($x^l_"local" : tau^l_"local"$)$,
      $#ov($alpha_i$).#kw("length") = #dfield($f_d$, "lifetimes").#kw("length")
        quad #ov($tau_j$).#kw("length") = #dfield($f_d$, "typeVars").#kw("length")$,
      $m = #ov($o p_k$).#kw("length") = #ov($v_k$).#kw("length")
        quad #ov($v_k$).#kw("length") = #dfield($f_d$, "inputs").#kw("length")$,
      $forall k < m. thin #evalop($S$, $o p_k$, $v_k$)$,
      $sigma = {#dat($f_d$, "lifetimes", $i$) |-> alpha_i,
        #dat($f_d$, "typeVars", $j$) |-> tau_j}$,
      $forall k < m. thin #compat($#layout($v_k$)$,
        $#tsubst($sigma$, $tau^k_"input"$)$)$,
      $#kw("vars") = #xout |->
        #vbot($#tsubst($sigma$, $#dfield($f_d$, "output")$)$),
        #ov($x^k_"input" |-> v_k$),
        #ov($x^l_"local" |->
          #vbot($#tsubst($sigma$, $tau^l_"local"$)$)$)$,
      $#allocframe($S$, $#kw("vars").#kw("reverse")$, $S_e$)
        quad b = #tsubst($sigma$, $#dfield($f_d$, "body")$)$,
      $#callinit($S$, $f$, $#ov($alpha_i$)$, $#ov($tau_j$)$, $#ov($o p_k$)$, $S_e$, $b$)$) $,
    $ #nrule(name: [Eval-Call-OutOfFuel],
      $$,
      $#stmt($S$, $0$,
        $#ecall($p$, $f$, $#ov($alpha$)$, $#ov($tau$)$, $#ov($o p$)$)$, $#ooutoffuel$)$) $,
    $ #nrule(name: [Eval-Call-Body-Return],
      $#callinit($S$, $f$, $#ov($alpha$)$, $#ov($tau$)$, $#ov($o p$)$, $S_e$, $b$)$,
      $#stmt($S_e$, $n$, $b$, $(#rreturn, S_1)$)$,
      $#evalop($S_1$, $#emove($#xout$)$, $v_"out"$)$,
      $#pop($S_1$, $S_2$) quad #place($S_2$, $p$, $v_"dest"$, $pi$)$,
      $#compat($#layout($v_"out"$)$, $#layout($v_"dest"$)$)
        quad #swrite($S_2$, $pi$, $v_"out"$, $S_3$)$,
      $#stmt($S$, $n + 1$,
        $#ecall($p$, $f$, $#ov($alpha$)$, $#ov($tau$)$, $#ov($o p$)$)$,
        $(#runit, S_3)$)$) $,
    $ #nrule(name: [Eval-Call-Body-Stop],
      $#callinit($S$, $f$, $#ov($alpha$)$, $#ov($tau$)$, $#ov($o p$)$, $S_e$, $b$)$,
      $#stmt($S_e$, $n$, $b$, $o$)
        quad o in {#oabort, #ooutoffuel}$,
      $#stmt($S$, $n + 1$,
        $#ecall($p$, $f$, $#ov($alpha$)$, $#ov($tau$)$, $#ov($o p$)$)$, $o$)$) $,
  ),
  caption: [Function calls],
)

Calling a function pointer first evaluates the operand that gives the function
pointer, then proceeds like a regular call:

#figure(
  grid(columns: 1, row-gutter: 1.2em,
    $ #nrule(name: [Eval-CallPtr-OutOfFuel],
      $$,
      $#stmt($S$, $0$, $#ecallptr($p$, $o p_f$, $#ov($alpha$)$, $#ov($o p$)$)$, $#ooutoffuel$)$) $,
    $ #nrule(name: [Eval-CallPtr-Body-Return],
      $#evalop($S$, $o p_f$, $#vfnptr($f$, $#ov($tau$)$)$)
        quad #dlookup($cal(D)$, $f$) = f_d$,
      $#callinit($S$, $f$, $#erased-args($f_d$)$, $#ov($tau$)$, $#ov($o p$)$, $S_e$, $b$)$,
      $#stmt($S_e$, $n$, $b$, $(#rreturn, S_1)$)$,
      $#evalop($S_1$, $#emove($#xout$)$, $v_"out"$)$,
      $#pop($S_1$, $S_2$) quad #place($S_2$, $p$, $v_"dest"$, $pi$)$,
      $#compat($#layout($v_"out"$)$, $#layout($v_"dest"$)$)
        quad #swrite($S_2$, $pi$, $v_"out"$, $S_3$)$,
      $#stmt($S$, $n + 1$, $#ecallptr($p$, $o p_f$, $#ov($alpha$)$, $#ov($o p$)$)$, $(#runit, S_3)$)$) $,
    $ #nrule(name: [Eval-CallPtr-Body-Stop],
      $#evalop($S$, $o p_f$, $#vfnptr($f$, $#ov($tau$)$)$)
        quad #dlookup($cal(D)$, $f$) = f_d$,
      $#callinit($S$, $f$, $#erased-args($f_d$)$, $#ov($tau$)$, $#ov($o p$)$, $S_e$, $b$)$,
      $#stmt($S_e$, $n$, $b$, $o$)
        quad o in {#oabort, #ooutoffuel}$,
      $#stmt($S$, $n + 1$, $#ecallptr($p$, $o p_f$, $#ov($alpha$)$, $#ov($o p$)$)$, $o$)$) $,
  ),
  caption: [Function pointer calls],
)

= Program evaluation

*Program outcomes:*
$
  o_p ::=& &"          "& "program outcome" \
    & #ooutoffuel && "exhausted fuel" \
    & #oabort && "aborted execution" \
    & v : #tu32 && "returned value"
$

Given a function $f$ of type $#kw("fn") (#tu32) -> #tu32$, we can use $f$ as
a program entry point: evaluating a program with entry point $f$
and input $v : #tu32$ simply evaluates the call of $f$ on $v$ in an empty state.

#figure(
  grid(columns: 1, row-gutter: 1.2em,
    $ #nrule(name: [Program-Init],
      $#dlookup($cal(D)$, $f$) = f_d$,
      $#dfield($f_d$, "lifetimes") = [] quad #dfield($f_d$, "typeVars") = []$,
      $#dfield($f_d$, "inputs") = [x_"input" : #tu32]
        quad #dfield($f_d$, "output") = #tu32$,
      $#dfield($f_d$, "locals") = #ov($x^l_"local" : tau^l_"local"$)$,
      $#kw("vars") = #xout |-> #vbot($#tu32$), x_"input" |-> v : #tu32,
        #ov($x^l_"local" |-> #vbot($tau^l_"local"$)$)$,
      $#allocframe($(nothing, [])$, $#kw("vars").#kw("reverse")$, $S_e$)
        quad b = #dfield($f_d$, "body")$,
      $#proginit($f$, $(v : #tu32)$, $S_e$, $b$)$) $,
    $ #nrule(name: [Eval-Program-Return],
      $#proginit($f$, $(v : #tu32)$, $S_e$, $b$)$,
      $#stmt($S_e$, $n$, $b$, $(#rreturn, S_1)$)$,
      $#evalop($S_1$, $#emove($#xout$)$, $v' : #tu32$)$,
      $#progeval($n$, $f$, $v : #tu32$, $v' : #tu32$)$) $,
    $ #nrule(name: [Eval-Program-Stop],
      $#proginit($f$, $(v : #tu32)$, $S_e$, $b$)$,
      $#stmt($S_e$, $n$, $b$, $o$)
        quad o in {#oabort, #ooutoffuel}$,
      $#progeval($n$, $f$, $v : #tu32$, $o$)$) $,
  ),
  caption: [Program evaluation],
)

*Theorem (borrow-checked programs do not go wrong).*
Given a declaration context $cal(D)$ that is well-formed and borrow-checks
and an entry point $f$ of type $#kw("fn") (#tu32) -> #tu32$,
calling $f$ on an input $v : #tu32$ either diverges, aborts, or computes a result:
$
  & (forall n. thin #progeval($n$, $f$, $v : #tu32$, $#ooutoffuel$)) or \
  & (exists n, o_p. thin
      (forall n' >= n. thin #progeval($n'$, $f$, $v : #tu32$, $o_p$)) and
      (o_p = #oabort or exists v'. thin o_p = (v' : #tu32))).
$
This theorem is proved in Lean in `lean/BorrowCheck/Sim.lean`.

= Determinism up to block identifier substitution

== Closed states and block identifier substitutions

A state $S = (H, Omega)$ is #kw("closed") if every block identifier is in the heap
domain; that is: every block identifier that is used by a pointer anywhere in the
heap refers to a block that was allocated at some point (of course, this block may
no longer be allocated).

More formally, we note $#kw("ids") (v)$ the set of block identifiers occurring in $v$:
$
  #kw("ids") (v_"lit") &:= nothing \
  #kw("ids") (#vbot($tau$)) &:= nothing \
  #kw("ids") (#vfnptr($f$, $#ov($tau$)$)) &:= nothing \
  #kw("ids") (#pvptr($(id_"block", Pi)$, $tau$)) &:= {id_"block"} \
  #kw("ids") ((#ov($v_i$))) &:= union.big_i #kw("ids") (v_i) \
  #kw("ids") (#pvadt($Tau$, $n$, $#ov($tau$)$, $#ov($v_i$)$))
    &:= union.big_i #kw("ids") (v_i).
$
A state $S = (H, Omega)$ is #kw("closed") if for every binding
$(x |-> id_"block") in Omega$, we have $id_"block" in #dom($H$)$, and
for every entry $H[id_"block"] = v$ we have
$#kw("ids") (v) subset.eq #dom($H$)$.

If $sigma$ is an injective function from block identifier to block
identifier, we define the substitution of block identifiers in values, environments,
heaps, states, and outcomes the obvious way:
$
  sigma(id_"block", Pi) &:= (sigma(id_"block"), Pi) \
  sigma(#vbot($tau$)) &:= #vbot($tau$) \
  sigma(#pvptr($pi$, $tau$)) &:= #pvptr($sigma(pi)$, $tau$) \
  sigma(#vfnptr($f$, $#ov($tau$)$)) &:= #vfnptr($f$, $#ov($tau$)$) \
  sigma(H) &:= {sigma(id_"block") |-> sigma(#kw("block"))
    bar (id_"block" |-> #kw("block")) in H} \
  sigma(x |-> id_"block") &:= x |-> sigma(id_"block") \
  sigma((H, Omega)) &:= (sigma(H), sigma(Omega)) \
  sigma((r, S)) &:= (r, sigma(S)) \
  sigma(#oabort) &:= #oabort \
  sigma(#ooutoffuel) &:= #ooutoffuel.
$

== Determinism theorem

We prove that PL is deterministic modulo block identifier substitutions.

*PL is deterministic:*
Fix a declaration context $cal(D)$,
a _closed_ initial state $S$, and fuel $n$.

For any statement $s$, we have:
$
  & #stmt($S$, $n$, $s$, $o$) ==> \
  & #stmt($S$, $n$, $s$, $o'$) ==> \
  & exists sigma. thin #kw("injective") (sigma) and \
  & sigma(S) = S and \
  & o' = sigma(o).
$
#block(width: 100%, breakable: false)[

Likewise, for any block $b$, we have:
$
  & #stmt($S$, $n$, $b$, $o$) ==> \
  & #stmt($S$, $n$, $b$, $o'$) ==> \
  & exists sigma. thin #kw("injective") (sigma) and \
  & sigma(S) = S and \
  & o' = sigma(o).
$
]
