#import "../helpers.typ": *
= Statement evaluation <sec-statements>

== Results and outcomes

Because statements and blocks may branch, a statement evaluates to a _set_
of outcomes, written $#kw("Out")$.

A *result* records how the statement gave control back:
$
  r ::=& &"               "& "result" \
    & #runit && "successful evaluation" \
    & #rreturn && "return from the function" \
    & #rbreak($n$) && "break out of the " n "-th enclosing loop" \
    & #rcontinue($n$) && "continue the " n "-th enclosing loop" \
$

An *outcome* is either #oabort --- the program stopped, so there is no state left
to speak of --- or a result paired with the lifetime context and the environment
that were reached:
$
  o ::=& &"               "& "outcome" \
    & #oabort && "the program aborted" \
    & #ostate($r$, $Gamma$, $Omega$) && "control given back with " r \
$

We use $#kw("Out")$ to refer to a set of outcomes, and the two judgements
$
  #jevalstmt($cal(D)$, $Delta$, $Gamma$, $Omega$, $s$, $#kw("Out")$)
  quad quad
  #jevalblock($cal(D)$, $Delta$, $Gamma$, $Omega$, $sblock$, $#kw("Out")$)
$
state that evaluating the statement $s$ (resp. the block $sblock$) in the environment
$Omega$, under the declaration context $cal(D)$, the type-variable context
$Delta$ and the lifetime context $Gamma$, may give control back in the ways
described by $#kw("Out")$. The two judgements are mutually defined: a
#kw("loop"), a #kw("switch") and a #kw("match") all evaluate blocks, and a block
evaluates statements.

== Statement evaluation rules

We give the rules for statement evaluation below.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Eval-Abort],
      $$,
      $#jevalstmt($cal(D)$, $Delta$, $Gamma$, $Omega$, $#eabort$,
        ${#oabort}$)$,
    ) $,
    $ #nrule(
      name: [Eval-Nop],
      $$,
      $#jevalstmt($cal(D)$, $Delta$, $Gamma$, $Omega$, $#enop$,
        ${#ostate($#runit$, $Gamma$, $Omega$)}$)$,
    ) $,
    $ #nrule(
      name: [Eval-Return],
      $$,
      $#jevalstmt($cal(D)$, $Delta$, $Gamma$, $Omega$, $#ereturn$,
        ${#ostate($#rreturn$, $Gamma$, $Omega$)}$)$,
    ) $,
    $ #nrule(
      name: [Eval-Break],
      $$,
      $#jevalstmt($cal(D)$, $Delta$, $Gamma$, $Omega$, $#ebreak($n$)$,
        ${#ostate($#rbreak($n$)$, $Gamma$, $Omega$)}$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Continue],
      $$,
      $#jevalstmt($cal(D)$, $Delta$, $Gamma$, $Omega$, $#econtinue($n$)$,
        ${#ostate($#rcontinue($n$)$, $Gamma$, $Omega$)}$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Assign],
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $r v$, $tau_"rv"$, $Omega_1$)
        quad #jplaceg($Gamma$, $Omega_1$, $p$, $#kmut$,
          $tau_"dest"$, $pi_"dest"$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("false")$, $tau_"dest"$)
        quad #jcompat($cal(D)$, $tau_"rv"$, $tau_"dest"$)$,
      $#jwrite($Omega_1$, $pi_"dest"$, $tau_"rv"$, $Omega_2$)$,
      $#jevalstmt($cal(D)$, $Delta$, $Gamma$, $Omega$, $#eassign($p$, $r v$)$,
        ${#ostate($#runit$, $Gamma$, $Omega_2$)}$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Free],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $#tbox($tau$)$, $pi$)
        quad #jforgetbc($cal(D)$, $Delta$, $Gamma$, $emptyset$,
          $#kw("false")$, $tau$)$,
      $#jcompat($cal(D)$, $tau_b$, $#tbox($tau$)$)
        quad #jwrite($Omega$, $pi$, $#tbot($tau_b$)$, $Omega'$)$,
      $#jevalstmt($cal(D)$, $Delta$, $Gamma$, $Omega$, $#efree($p$)$,
        ${#ostate($#runit$, $Gamma$, $Omega'$)}$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Switch],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $tau_"lit"$, $pi$)
        quad #pislit($tau_"lit"$)$,
      $b^?_"other" = emptyset arrow.r.double
        forall v_(l i t) : tau_"lit", thin exists i, thin v_(l i t) = l i t_i$,
      $forall i, thin #jevalblock($cal(D)$, $Delta$, $Gamma$, $Omega$,
        $b_i$, $#kw("Out")_i$) and #kw("Out")_i subset.eq #kw("Out")$,
      $forall b_"other", thin b^?_"other" = b_"other" arrow.r.double
        #jevalblock($cal(D)$, $Delta$, $Gamma$, $Omega$,
          $b_"other"$, $#kw("Out")_"other"$)
        and #kw("Out")_"other" subset.eq #kw("Out")$,
      $#jevalstmt($cal(D)$, $Delta$, $Gamma$, $Omega$,
        $#eswitch($p$, $| #ov($l i t arrow.r b$)$,
          $(| \_ arrow.r b_"other")^?$)$, $#kw("Out")$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Match-Cons],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$,
        tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon$)$), $pi$)
        quad n_l = n$,
      $#jevalblock($cal(D)$, $Delta$, $Gamma$, $Omega$, $b_l$, $#kw("Out")_l$)
        quad #kw("Out")_l subset.eq #kw("Out")$,
      $#jevalstmt($cal(D)$, $Delta$, $Gamma$, $Omega$,
        $#ematch($p$, $| #ov($#dcons($Tau$, $n_k$) arrow.r b_k$)$)$,
        $#kw("Out")$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Match-Adt],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$,
        $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]$, $pi$)$,
      $#dlookup($cal(D)$, $Tau$) = T_d
        quad forall k, thin n_k < #dfield($T_d$, "constructors").#kw("length")$,
      $forall n < #dfield($T_d$, "constructors").#kw("length"),
        thin exists k, thin n_k = n$,
      $forall k, thin #jwrite($Omega$, $pi$,
        tcons($Tau$, $n_k$, $#ov($tau$)$,
          $(#dfieldtypes($T_d$, $n_k$, $#ov($alpha^?$)$, $#ov($tau$)$))$),
        $Omega_k$)
        and #jevalblock($cal(D)$, $Delta$, $Gamma$, $Omega_k$,
          $b_k$, $#kw("Out")_k$) and #kw("Out")_k subset.eq #kw("Out")$,
      $#jevalstmt($cal(D)$, $Delta$, $Gamma$, $Omega$,
        $#ematch($p$, $| #ov($#dcons($Tau$, $n_k$) arrow.r b_k$)$)$,
        $#kw("Out")$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Loop],
      $#jlftctxle($Gamma$, $Gamma_f$)
        quad #jsubenv($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega_f$)$,
      $#jallvalid($Gamma_f$, $Omega_f$)$,
      $#jevalblock($cal(D)$, $Delta$, $Gamma_f$, $Omega_f$, $b$, $#kw("Out")$)$,
      $forall #ostate($r'$, $Gamma'$, $Omega'$) in #kw("Out"), thin
        r' != #runit and (r' = #rcontinue($0$) arrow.r.double
        #jlftctxle($Gamma'$, $Gamma_f$)
        and #jsubenv($cal(D)$, $Delta$, $Gamma'$, $Omega'$, $Omega_f$))$,
      $#kw("Out")' = {o' | exists o in #kw("Out"), thin #olift($o$) = o'}$,
      $#jevalstmt($cal(D)$, $Delta$, $Gamma$, $Omega$, $#eloop($b$)$,
        $#kw("Out")'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Call],
      $#dlookup($cal(D)$, $f$) = f_d
        quad #ov($alpha$).#kw("length") = #dfield($f_d$, "lifetimes").#kw("length")$,
      $#ov($tau$).#kw("length") = #dfield($f_d$, "typeVars").#kw("length")
        quad m = #ov($o p$).#kw("length") = #dfield($f_d$, "inputs").#kw("length")$,
      $sigma = {#dat($f_d$, "lifetimes", $i$) |-> alpha_i,
        #dat($f_d$, "typeVars", $j$) |-> tau_j}$,
      $forall i, thin #jlftlive($Gamma$, $alpha_i$)
        quad forall j, thin #jallvalid($Gamma$, $tau_j$)$,
      $forall j, thin #pwellformed($cal(D)$, $Delta$, $tau_j$)$,
      $forall j, thin #pendable($cal(D)$, $Delta$, $Gamma$, $tau_j$)$,
      $forall (alpha <= beta) in #dfield($f_d$, "lifetimeConstraints"), thin
        #jlftle($Gamma$, tsubst($sigma$, $alpha$), tsubst($sigma$, $beta$))$,
      $forall j, thin #dat($f_d$, "move", $j$) arrow.r.double
        #pmoveable($cal(D)$, $Delta$, $tau_j$)$,
      $forall j, thin
        #dat($f_d$, "forget", $j$) arrow.r.double
        #jforgetbc($cal(D)$, $Delta$, $Gamma$, $emptyset$,
          $#kw("false")$, $tau_j$)$,
      $forall k < m, thin #jeval($cal(D)$, $Delta$, $Gamma$, $Omega_k$,
        $o p_k$, $upsilon_k$, $Omega_(k+1)$)$,
      $forall k < m, thin #jsubtype($cal(D)$, $Delta$, $Gamma$, $emptyset$,
        $upsilon_k$,
        tsubst($sigma$, $#dat($f_d$, "inputs", $k$).#kw("type")$))$,
      $tau_"out" = #tsubst($sigma$, $#dfield($f_d$, "output")$)
        quad #jplaceg($Gamma$, $Omega_m$, $p$, $#kmut$,
          $tau_"dest"$, $pi_"dest"$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("false")$,
          $tau_"dest"$)
        quad #jcompat($cal(D)$, $tau_"out"$, $tau_"dest"$)
        quad #jwrite($Omega_m$, $pi_"dest"$, $tau_"out"$, $Omega'$)$,
      $#jevalstmt($cal(D)$, $Delta$, $Gamma$, $Omega_0$,
        $#ecall($p$, $f$, $#ov($alpha$)$, $#ov($tau$)$, $#ov($o p$)$)$,
        ${#oabort, #ostate($#runit$, $Gamma$, $Omega'$)}$)$,
    ) $),
  ),
  caption: [Statement evaluation rules],
) <fig-statement-eval>

#info[#link(<fig-statement-eval>)[_Eval-Match-Adt_]
updates the expanded constructor application at $pi$:
in the branches we are refining the knowledge we have of the ADT.
When the constructor is known, we can use _Eval-Match-Cons_ to directly select
the proper branch. Note that it is perfectly fine to forbid using _Eval-Match-Cons_
to force borrow-checking all branches, as rustc does: we can always fold a constructor
with a subtyping step before the match, in which case _Eval-Match-Adt_ applies
(a previous version of this rule allow subptyping the type at $p$).]

#link(<fig-statement-eval>)[_Eval-Assign_] proceeds in three steps:
+ Evaluate the rvalue $r v$, producing a type $tau_"rv"$ and an updated environment $Omega_1$.
+ Access the destination place $p$ for writing, obtaining its current type $tau_"dest"$ and environment path $pi_"dest"$. The type $tau_"dest"$ must be forgettable (a subtype of $bot$) and compatible with the rvalue type.
+ Write $tau_"rv"$ at path $pi_"dest"$ in $Omega_1$, producing the final environment $Omega_2$.

Calling a function requires satisfying the moveability, forgettability and lifetime constraints
declared by the function declaration.
Every supplied type argument must also be well formed.
A call has two outcomes: the callee either aborts, or returns an output of the expected type.

#todo[Remove the constraint that every type argument must be endable after we update the type system.]

#link(<fig-statement-eval>)[_Eval-Loop_] is checked against a *fixed point*
$(Gamma_f, Omega_f)$: the entry state must be included in it
($#jlftctxle($Gamma$, $Gamma_f$)$ and
$#jsubenv($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega_f$)$), the body is
evaluated from it, and every way the body loops back --- that is, every
$#rcontinue($0$)$ outcome --- must land back inside it.
Every evaluation of the body must finish with an explicit #kw("break"), #kw("continue"), #ereturn or #eabort;
evaluating to #runit is not permitted.
When transmitting #kw("break") or #kw("continue") to outer loops we decrease the counter $n$:

$
  #olift($#oabort$) &::= #oabort \
  #olift($#ostate($#rreturn$, $Gamma$, $Omega$)$)
    &::= #ostate($#rreturn$, $Gamma$, $Omega$) \
  #olift($#ostate($#rbreak($0$)$, $Gamma$, $Omega$)$)
    &::= #ostate($#runit$, $Gamma$, $Omega$) \
  #olift($#ostate($#rbreak($(n + 1)$)$, $Gamma$, $Omega$)$)
    &::= #ostate($#rbreak($n$)$, $Gamma$, $Omega$) \
  #olift($#ostate($#rcontinue($(n + 1)$)$, $Gamma$, $Omega$)$)
    &::= #ostate($#rcontinue($n$)$, $Gamma$, $Omega$)
$

A $#rbreak($0$)$ leaves the loop and becomes an ordinary $#runit$, while an outer
#kw("break") or #kw("continue") loses one level. The function is *partial* on
purpose: it is undefined on $#runit$, which the premises rule out, and on
$#rcontinue($0$)$, which loops back instead of leaving the loop. Outcomes on
which it is undefined simply do not contribute to $#kw("Out")'$.

#figure(
  grid(
    columns: 1,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Eval-Switch-Symbolic],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$,
        $#tsymb($s$, $#tbool$)$, $pi$)$,
      $#jevalblock($cal(D)$, $Delta$, $Gamma$,
        $#simpifs($s$, $#ktrue$, $#pexpand($s$, $#ktrue$, $Omega$)$)$,
        $b_"true"$, $#kw("Out")_"true"$)$,
      $#jevalblock($cal(D)$, $Delta$, $Gamma$,
        $#simpifs($s$, $#kfalse$, $#pexpand($s$, $#kfalse$, $Omega$)$)$,
        $b_"false"$, $#kw("Out")_"false"$)$,
      $#kw("Out")_"true" union #kw("Out")_"false" subset.eq #kw("Out")$,
      $#jevalstmt($cal(D)$, $Delta$, $Gamma$, $Omega$,
        $#eswitch($p$, $#ktrue arrow.r b_"true" | #kfalse arrow.r b_"false"$,
          $$)$, $#kw("Out")$)$,
    ) $,
  ),
  caption: [Statement evaluation: switching over a symbolic value],
) <fig-statement-eval-symbolic>

The function $#pexpand($s$, $b$, $tau$)$ replaces the symbolic value $s$ with
$b$ in the current types. It only explores the current types: it does not dive into
promised types, future types (i.e., mutable loans), layouts, the type parameters of
ADTs or the ended mutable borrows (we lift $#kw("expand")$ and $#kw("simp_ifs")$
to lists pointwise):
#[
#show math.equation: set block(breakable: true)
$
  #pexpand($s$, $b$, $tau_"lit"$) &::= tau_"lit" \
  #pexpand($s$, $b$, $a$) &::= a \
  #pexpand($s$, $b$, $(#ov($tau$))$) &::= (#pexpand($s$, $b$, $#ov($tau$)$)) \
  #pexpand($s$, $b$, $#tmutb($alpha$, $tau_p$, $tau_c$)$)
    &::= #tmutb($alpha$, $tau_p$, $#pexpand($s$, $b$, $tau_c$)$) \
  #pexpand($s$, $b$, $#tmutb($emptyset$, $tau_p$, $tau_c$)$)
    &::= #tmutb($emptyset$, $tau_p$, $tau_c$) \
  #pexpand($s$, $b$, $#tshrb($alpha^?$, $tau$)$)
    &::= #tshrb($alpha^?$, $#pexpand($s$, $b$, $tau$)$) \
  #pexpand($s$, $b$, $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$)
    &::= #tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$) \
  #pexpand($s$, $b$, $#tbox($tau$)$) &::= #tbox($#pexpand($s$, $b$, $tau$)$) \
  #pexpand($s$, $b$, $#tadt($Tau$, $#ov($alpha^?$)$, $#ov($tau$)$)$)
    &::= #tadt($Tau$, $#ov($alpha^?$)$, $#ov($tau$)$) \
  #pexpand($s$, $b$, $#tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon$)$)$)
    &::= #tcons($Tau$, $n$, $#ov($tau$)$,
      $#pexpand($s$, $b$, $#ov($upsilon$)$)$) \
  #pexpand($s$, $b$, $#tmutl($alpha^?$, $tau$)$) &::= #tmutl($alpha^?$, $tau$) \
  #pexpand($s$, $b$, $#tshrl($alpha^?$, $tau$)$)
    &::= #tshrl($alpha^?$, $#pexpand($s$, $b$, $tau$)$) \
  #pexpand($s$, $b$, $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$)
    &::= #tresl($alpha^?$, $tau_p$, $#pexpand($s$, $b$, $tau_c$)$, $beta^?$, $tau_f$) \
  #pexpand($s$, $b$, $#tbot($tau$)$) &::= #tbot($tau$) \
  #pexpand($s$, $b$, $#tsymb($s'$, $tau_"lit"$)$)
    &::= #kw("if") thin s = s' and tau_"lit" in {#tbool, #ktrue, #kfalse}
      thin #kw("then") thin b
      thin #kw("else") thin #tsymb($s'$, $tau_"lit"$) \
  #pexpand($s$, $b$, $#tite($s'$, $tau_0$, $tau_1$)$)
    &::= #tite($s'$, $#pexpand($s$, $b$, $tau_0$)$, $#pexpand($s$, $b$, $tau_1$)$) \
  #pexpand($s$, $b$, $Omega$) &::=
    [(x, #pexpand($s$, $b$, $tau$)) | (x, tau) in Omega].
$
]

#info[$#kw("expand")$ can update a symbolic singleton type in a non-consistent manner
(e.g., by replacing $#tsymb($s$, $#ktrue$)$ with $#kfalse$). This is fine,
because if it happens, it simply means the code path is actually unreachable.]

#info[$#kw("expand")$ doesn't dive into the current type of borrows with lifetime
$emptyset$ because of a technical issue with cyclic mutable borrows in $"LLBC"^alpha$.]

The function $#simpifs($s$, $b$, $tau$)$ simplifies the `if then else` types.
It dives into all the types but the layouts:
#[
#show math.equation: set block(breakable: true)
$
  #simpifs($s$, $b$, $tau_"lit"$) &::= tau_"lit" \
  #simpifs($s$, $b$, $a$) &::= a \
  #simpifs($s$, $b$, $(#ov($tau$))$) &::= (#simpifs($s$, $b$, $#ov($tau$)$)) \
  #simpifs($s$, $b$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)
    &::= #tmutb($alpha^?$, $#simpifs($s$, $b$, $tau_p$)$, $#simpifs($s$, $b$, $tau_c$)$) \
  #simpifs($s$, $b$, $#tshrb($alpha^?$, $tau$)$)
    &::= #tshrb($alpha^?$, $#simpifs($s$, $b$, $tau$)$) \
  #simpifs($s$, $b$, $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$)
    &::= #tresb($alpha^?$, $#simpifs($s$, $b$, $tau_p$)$, $beta^?$,
      $#simpifs($s$, $b$, $tau_f$)$) \
  #simpifs($s$, $b$, $#tbox($tau$)$) &::= #tbox($#simpifs($s$, $b$, $tau$)$) \
  #simpifs($s$, $b$, $#tadt($Tau$, $#ov($alpha^?$)$, $#ov($tau$)$)$)
    &::= #tadt($Tau$, $#ov($alpha^?$)$, $#simpifs($s$, $b$, $#ov($tau$)$)$) \
  #simpifs($s$, $b$, $#tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon$)$)$)
    &::= #tcons($Tau$, $n$, $#ov($tau$)$,
      $#simpifs($s$, $b$, $#ov($upsilon$)$)$) \
  #simpifs($s$, $b$, $#tmutl($alpha^?$, $tau$)$)
    &::= #tmutl($alpha^?$, $#simpifs($s$, $b$, $tau$)$) \
  #simpifs($s$, $b$, $#tshrl($alpha^?$, $tau$)$)
    &::= #tshrl($alpha^?$, $#simpifs($s$, $b$, $tau$)$) \
  #simpifs($s$, $b$, $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$)
    &::= #tresl($alpha^?$, $tau'_p$, $tau'_c$, $beta^?$, $tau'_f$) \
  & quad "where" tau'_x = #simpifs($s$, $b$, $tau_x$) \
  #simpifs($s$, $b$, $#tbot($tau$)$) &::= #tbot($tau$) \
  #simpifs($s$, $b$, $#tsymb($s'$, $tau_"lit"$)$)
    &::= #tsymb($s'$, $tau_"lit"$) \
  #simpifs($s$, $b$, $#tite($s'$, $tau_0$, $tau_1$)$) &::= \
  & quad #kw("if") thin s = s' thin #kw("then") \
  & quad quad #kw("if") thin b thin #kw("then") thin
    #simpifs($s$, $b$, $tau_0$) \
  & quad quad #kw("else") thin #simpifs($s$, $b$, $tau_1$) \
  & quad #kw("else") \
  & quad quad #tite($s'$,
      $#simpifs($s$, $b$, $tau_0$)$, $#simpifs($s$, $b$, $tau_1$)$) \
  #simpifs($s$, $b$, $Omega$) &::=
    [(x, #simpifs($s$, $b$, $tau$)) | (x, tau) in Omega].
$
]

== Block evaluation rules

A block may apply a reorganization (@sec-reorganization) at any time.
Only outcomes with result $#runit$ continue evaluation with the remaining
statements; every other outcome is just transmitted.

#figure(
  grid(
    columns: 1,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Eval-Block-Empty],
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega'$)$,
      $#jevalblock($cal(D)$, $Delta$, $Gamma$, $Omega$, $#bnil$,
        ${#ostate($#runit$, $Gamma'$, $Omega'$)}$)$,
    ) $,
    $ #nrule(
      name: [Eval-Block-Seq],
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega'$)
        quad #jevalstmt($cal(D)$, $Delta$, $Gamma'$, $Omega'$, $s$,
          $#kw("Out")$)$,
      $forall o in #kw("Out"), thin forall Gamma_o Omega_o, thin
        o = #ostate($#runit$, $Gamma_o$, $Omega_o$) arrow.r.double
        #jevalblock($cal(D)$, $Delta$, $Gamma_o$, $Omega_o$, $b$,
          $#kw("Out")_o$)$,
      $forall o in #kw("Out"), thin
        (forall Gamma_o Omega_o, thin
          o != #ostate($#runit$, $Gamma_o$, $Omega_o$)) arrow.r.double
        #kw("Out")_o = {o}$,
      $#kw("Out")' = union.big_(o in #kw("Out")) #kw("Out")_o$,
      $#jevalblock($cal(D)$, $Delta$, $Gamma$, $Omega$, $#bcons($s$, $b$)$,
        $#kw("Out")'$)$,
    ) $,
  ),
  caption: [Block evaluation rules],
) <fig-block-eval>
